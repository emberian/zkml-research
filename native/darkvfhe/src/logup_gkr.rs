//! Native 61-Bit `D1b` LogUp-GKR Fraction-Tree Prover & Verifier + `ProveKit v2` Subdomain
//! Table Multiplicity Projection over `T = [0, 2^20)`.
//!
//! Implements helper-free projective fraction-tree LogUp-GKR (`Assurance/AirSumcheckCubic.lean`,
//! `notes/trace-packing-and-zk-whir.md` §2, `notes/vfhe-hoisted-certificate-breakthrough.md` §2.2):
//! - Counts exact lookup multiplicities `m[0..2^20]` in `rayon` parallel across all digit columns;
//! - Commits `m` once on the `2^20` subdomain (`ProveKit v2` `pi(x) = x^{2^{k_1 - 20}}`);
//! - Samples `c in {3, 4}` independent 61-bit basefield challenges `alpha_0..alpha_{c-1} in F_p`
//!   (`40.68` bits/chal at `2^18` chunked trees => `c = 3` gives `122.0` bits; `32.0+` bits/chal
//!   at monolithic `M <= 2^29` => `c = 4` gives `>= 128.0` bits);
//! - Evaluates projective binary fraction trees `(P, Q)` bottom-up in `rayon` parallel (`0` field
//!   inversions inside the tree!), deterministically checks non-zero root denominators (`Q_root != 0`,
//!   sealing poles), checks rational equality `sum_b P_{w,b}/Q_{w,b} == P_tab/Q_tab`, and proves every
//!   tree layer via degree-3 `cubicForm` GKR sumchecks (`E(x)*(A(x)*B(x) + C(x)*D(x))`), discharging
//!   `id(z_tab) = sum_{b=0}^{19} 2^b z_b` in `20` muls and `sel_{[0, M)}(z_w)` in `O(log M)` muls!

use crate::succinct_pcs::{
    finalize_sha512_400, Digest400, Ext5, Ext5Field, PcsTranscript512, DIGEST400_LEN,
};
use crate::FastPrime61;
use rayon::prelude::*;
use serde::{Deserialize, Serialize};
use sha2::{Digest, Sha256, Sha512};

pub const TABLE_LOG2: usize = 20;
pub const TABLE_SIZE: usize = 1 << TABLE_LOG2; // 1,048,576

#[derive(Clone, Copy, Debug, PartialEq, Eq, Serialize, Deserialize)]
pub enum LogUpConfig {
    /// Chunked `2^18`-leaf witness trees with `c = 3` challenges (`3 * 40.68 = 122.0` bits).
    BatchedC3 { chunk_log2: usize },
    /// Monolithic witness tree with `c = 4` challenges (`>= 128.0` bits up to `M = 2^29`).
    MonolithicC4,
    /// Monolithic witness tree with `c = 5` challenges (`>= 185.0` bits up to `M = 2^24`).
    MonolithicC5,
}

impl LogUpConfig {
    pub fn num_challenges(&self) -> usize {
        match self {
            LogUpConfig::BatchedC3 { .. } => 3,
            LogUpConfig::MonolithicC4 => 4,
            LogUpConfig::MonolithicC5 => 5,
        }
    }
}

/// One layer of a multi-challenge GKR fraction-tree proof (`k >= 1` variables -> `k + 1` variables).
#[derive(Clone, Debug, Serialize, Deserialize)]
pub struct GkrLayerProof {
    /// Degree-3 sumcheck round polynomials `[k0, k1, k2, k3]` for each of the `k` variables.
    pub sumcheck_rounds: Vec<[u64; 4]>,
    /// Terminal child evaluations `(p_l, p_r, q_l, q_r)` per challenge `ell in 0..c`.
    pub child_evals: Vec<[u64; 4]>,
}

/// Complete GKR proof for one binary fraction tree of depth `depth` (`2^depth` leaves).
#[derive(Clone, Debug, Serialize, Deserialize)]
pub struct FractionTreeProof {
    pub depth: usize,
    pub active_len: usize,
    /// Root numerators & denominators `(P_0, Q_0)` per challenge `ell in 0..c`.
    pub roots: Vec<[u64; 2]>,
    /// Direct children `(P_L, P_R, Q_L, Q_R)` of the root (`0 -> 1` step) per challenge `ell in 0..c`.
    pub layer1_vals: Vec<[u64; 4]>,
    /// Degree-3 GKR sumchecks for layers `1 -> 2`, ..., `(depth - 1) -> depth`.
    pub layers: Vec<GkrLayerProof>,
    /// Final multilinear evaluation of the leaf payload (`f_pad(z_leaf)` for witness, `m(z_leaf)` for table).
    pub leaf_payload_eval: u64,
}

/// Complete `D1b` LogUp-GKR + `ProveKit v2` Subdomain Projection Proof.
#[derive(Clone, Debug, Serialize, Deserialize)]
pub struct LogUpGkrProof {
    pub config: LogUpConfig,
    pub total_lookups: usize,
    /// SHA-256 commitment root of the `2^20` subdomain-projected multiplicity vector `m[0..2^20]`.
    pub mult_commitment: [u8; 32],
    pub witness_trees: Vec<FractionTreeProof>,
    pub table_tree: FractionTreeProof,
}

impl LogUpGkrProof {
    /// Exact serialized proof byte size of the GKR + commitment transcript (excluding raw Stage-1 witness).
    pub fn succinct_bytes(&self) -> usize {
        let tree_bytes = |t: &FractionTreeProof| -> usize {
            let mut b = 16 + t.roots.len() * 16 + t.layer1_vals.len() * 32 + 8;
            for l in &t.layers {
                b += l.sumcheck_rounds.len() * 32 + l.child_evals.len() * 32;
            }
            b
        };
        32 + 16
            + self.witness_trees.iter().map(tree_bytes).sum::<usize>()
            + tree_bytes(&self.table_tree)
    }
}

#[derive(Clone)]
struct FsTranscript {
    state: [u8; 32],
}

impl FsTranscript {
    fn new(domain_sep: &str, p: u64, context_digest: &[u8; 32]) -> Self {
        let mut h = Sha256::new();
        h.update(b"DARKVFHE_D1B_GKR|");
        h.update(domain_sep.as_bytes());
        h.update(p.to_le_bytes());
        h.update(context_digest);
        FsTranscript {
            state: h.finalize().into(),
        }
    }

    fn absorb_bytes(&mut self, data: &[u8]) {
        let mut h = Sha256::new();
        h.update(self.state);
        h.update(data);
        self.state = h.finalize().into();
    }

    fn absorb_u64s(&mut self, vals: &[u64]) {
        let mut h = Sha256::new();
        h.update(self.state);
        for &v in vals {
            h.update(v.to_le_bytes());
        }
        self.state = h.finalize().into();
    }

    fn squeeze_fp(&mut self, fp: &FastPrime61, tag: u64) -> u64 {
        let mut h = Sha256::new();
        h.update(self.state);
        h.update(b"CHAL");
        h.update(tag.to_le_bytes());
        let out: [u8; 32] = h.finalize().into();
        self.state = out;
        let lo = u128::from_le_bytes(out[0..16].try_into().unwrap());
        fp.red128(lo)
    }

    fn fork_sub(&self, label: &str, idx: u64) -> Self {
        let mut h = Sha256::new();
        h.update(self.state);
        h.update(b"SUB|");
        h.update(label.as_bytes());
        h.update(idx.to_le_bytes());
        FsTranscript {
            state: h.finalize().into(),
        }
    }
}

/// Compute `ProveKit v2` subdomain-projected commitment root of `mults[0..2^20]` in parallel.
pub fn commit_multiplicities(mults: &[u64]) -> [u8; 32] {
    assert_eq!(mults.len(), TABLE_SIZE);
    let chunk_hashes: Vec<[u8; 32]> = mults
        .par_chunks(4096)
        .enumerate()
        .map(|(idx, ch)| {
            let mut h = Sha256::new();
            h.update(b"PKV2_SUBDOMAIN_M20|");
            h.update((idx as u32).to_le_bytes());
            for &v in ch {
                h.update(v.to_le_bytes());
            }
            h.finalize().into()
        })
        .collect();
    let mut root_h = Sha256::new();
    root_h.update(b"PKV2_ROOT|");
    for ch in &chunk_hashes {
        root_h.update(ch);
    }
    root_h.finalize().into()
}

/// Count exact multiplicities of `entries` in `[0, 2^20)` in `rayon` parallel.
/// Returns `Err` if an honest prover sees an out-of-range entry (cheating provers bypass via `prove_with_custom_mults`).
pub fn count_multiplicities_parallel(entries: &[u64]) -> Result<Vec<u64>, String> {
    if entries.is_empty() {
        return Ok(vec![0u64; TABLE_SIZE]);
    }
    let chunk_size = (entries.len() / rayon::current_num_threads().max(1)).max(65536);
    let partials: Result<Vec<Vec<u32>>, String> = entries
        .par_chunks(chunk_size)
        .map(|ch| {
            let mut hist = vec![0u32; TABLE_SIZE];
            for &v in ch {
                if v >= TABLE_SIZE as u64 {
                    return Err(format!("lookup entry {v} outside [0, 2^20)"));
                }
                hist[v as usize] += 1;
            }
            Ok(hist)
        })
        .collect();
    let partials = partials?;
    let mut total = vec![0u64; TABLE_SIZE];
    total
        .par_chunks_mut(16384)
        .enumerate()
        .for_each(|(blk, dst)| {
            let base = blk * 16384;
            for part in &partials {
                for (i, slot) in dst.iter_mut().enumerate() {
                    *slot += part[base + i] as u64;
                }
            }
        });
    Ok(total)
}

/// Build `eq(z, x)` over `{0, 1}^k` in little-endian bit order (`i = sum_{b=0}^{k-1} 2^b x_b`):
/// variable `z[0]` corresponds to stride `1` (`x_0`), ..., `z[k-1]` to stride `2^{k-1}`.
fn build_eq_le(fp: &FastPrime61, z: &[u64]) -> Vec<u64> {
    if z.len() >= 12 {
        let lo = 10usize;
        let eq_lo = build_eq_le(fp, &z[..lo]);
        let eq_hi = build_eq_le(fp, &z[lo..]);
        let lo_len = 1usize << lo;
        let mut out = vec![0u64; 1usize << z.len()];
        out.par_chunks_mut(lo_len)
            .zip(eq_hi.par_iter())
            .for_each(|(dst, &eh)| {
                for (slot, &el) in dst.iter_mut().zip(eq_lo.iter()) {
                    *slot = fp.mul(eh, el);
                }
            });
        return out;
    }
    let mut v = vec![1u64];
    for &zk in z.iter().rev() {
        let om = fp.sub(1, zk);
        let mut next = Vec::with_capacity(v.len() * 2);
        for &val in &v {
            next.push(fp.mul(val, om));
            next.push(fp.mul(val, zk));
        }
        v = next;
    }
    v
}

/// Evaluate `mle(vec, z)` in little-endian bit order in parallel.
pub fn eval_mle_le(fp: &FastPrime61, vec_padded: &[u64], z: &[u64]) -> u64 {
    assert_eq!(vec_padded.len(), 1usize << z.len());
    if z.is_empty() {
        return vec_padded[0] % fp.p;
    }
    if z.len() <= 14 {
        let eq = build_eq_le(fp, z);
        return fp.dot(vec_padded, &eq);
    }
    // Split high/low variables so memory stays tiny and parallelizes cleanly across cores!
    let lo_bits = z.len() / 2;
    let eq_lo = build_eq_le(fp, &z[..lo_bits]);
    let eq_hi = build_eq_le(fp, &z[lo_bits..]);
    let lo_len = 1usize << lo_bits;
    let hi_vals: Vec<u64> = vec_padded
        .par_chunks(lo_len)
        .map(|ch| fp.dot(ch, &eq_lo))
        .collect();
    fp.dot(&hi_vals, &eq_hi)
}

/// `O(d)` closed-form verifier evaluation of prefix indicator `sel_{[0, M)}(z_0..z_{d-1})`
/// under little-endian bit indexing `i = sum_{b=0}^{d-1} 2^b i_b`!
pub fn eval_prefix_selector_le(
    fp: &FastPrime61,
    active_len: usize,
    depth: usize,
    z: &[u64],
) -> u64 {
    assert_eq!(z.len(), depth);
    if depth == 0 {
        return if active_len >= 1 { 1 } else { 0 };
    }
    let full = 1usize << depth;
    if active_len >= full {
        return 1;
    }
    if active_len == 0 {
        return 0;
    }
    // Precompute suffix matches `prod_{t = b+1}^{d-1} eq(z_t, M_t)`:
    let mut suf = vec![1u64; depth + 1];
    for b in (0..depth).rev() {
        let bit = (active_len >> b) & 1;
        let term = if bit == 1 { z[b] } else { fp.sub(1, z[b]) };
        suf[b] = fp.mul(suf[b + 1], term);
    }
    let mut acc = 0u64;
    for b in 0..depth {
        if ((active_len >> b) & 1) == 1 {
            // Fix bit b to 0, bits > b to M_t, bits < b free (sum to 1)!
            acc = fp.add(acc, fp.mul(fp.sub(1, z[b]), suf[b + 1]));
        }
    }
    acc
}

/// `O(20)` closed-form verifier evaluation of `id(z_0..z_{19}) = sum_{b=0}^{19} 2^b z_b mod p`.
pub fn eval_table_identity_le(fp: &FastPrime61, z: &[u64]) -> u64 {
    let mut acc = 0u64;
    let mut pw2 = 1u64;
    for &zb in z {
        acc = fp.add(acc, fp.mul(pw2, zb));
        pw2 = fp.add(pw2, pw2);
    }
    acc
}

type FractionTreeLayers = (Vec<Vec<Vec<u64>>>, Vec<Vec<Vec<u64>>>);
type VerifiedTreeClaims = (Vec<u64>, Vec<u64>, Vec<u64>);

/// Build all layers `0..=depth` of a `c`-challenge projective binary fraction tree in `rayon` parallel.
/// Layer `0` has length `1` (root); layer `depth` has length `2^depth` (leaves).
fn build_fraction_tree_layers(
    fp: &FastPrime61,
    leaf_p: Vec<Vec<u64>>,
    leaf_q: Vec<Vec<u64>>,
    depth: usize,
) -> FractionTreeLayers {
    let c = leaf_p.len();
    let mut p_layers = vec![Vec::new(); depth + 1];
    let mut q_layers = vec![Vec::new(); depth + 1];
    p_layers[depth] = leaf_p;
    q_layers[depth] = leaf_q;

    for lvl in (1..=depth).rev() {
        let half = 1usize << (lvl - 1);
        let mut next_p = Vec::with_capacity(c);
        let mut next_q = Vec::with_capacity(c);
        for ell in 0..c {
            let pl = &p_layers[lvl][ell];
            let ql = &q_layers[lvl][ell];
            if half >= 4096 {
                let (np, nq): (Vec<u64>, Vec<u64>) = (0..half)
                    .into_par_iter()
                    .map(|x| {
                        let (p0, p1) = (pl[2 * x], pl[2 * x + 1]);
                        let (q0, q1) = (ql[2 * x], ql[2 * x + 1]);
                        (
                            fp.red128(p0 as u128 * q1 as u128 + p1 as u128 * q0 as u128),
                            fp.mul(q0, q1),
                        )
                    })
                    .unzip();
                next_p.push(np);
                next_q.push(nq);
            } else {
                let mut np = Vec::with_capacity(half);
                let mut nq = Vec::with_capacity(half);
                for x in 0..half {
                    let (p0, p1) = (pl[2 * x], pl[2 * x + 1]);
                    let (q0, q1) = (ql[2 * x], ql[2 * x + 1]);
                    np.push(fp.red128(p0 as u128 * q1 as u128 + p1 as u128 * q0 as u128));
                    nq.push(fp.mul(q0, q1));
                }
                next_p.push(np);
                next_q.push(nq);
            }
        }
        p_layers[lvl - 1] = next_p;
        q_layers[lvl - 1] = next_q;
    }
    (p_layers, q_layers)
}

/// Prove a single `c`-challenge binary fraction tree using degree-3 GKR sumchecks (`AirSumcheckCubic`).
fn prove_single_tree(
    fp: &FastPrime61,
    tr: &mut FsTranscript,
    p_layers: &[Vec<Vec<u64>>],
    q_layers: &[Vec<Vec<u64>>],
    leaf_payload_padded: &[u64],
    active_len: usize,
    depth: usize,
) -> (FractionTreeProof, Vec<u64>) {
    let c = p_layers[0].len();
    let roots: Vec<[u64; 2]> = (0..c)
        .map(|ell| [p_layers[0][ell][0], q_layers[0][ell][0]])
        .collect();
    for r in &roots {
        tr.absorb_u64s(r);
    }

    if depth == 0 {
        return (
            FractionTreeProof {
                depth: 0,
                active_len,
                roots,
                layer1_vals: Vec::new(),
                layers: Vec::new(),
                leaf_payload_eval: leaf_payload_padded[0] % fp.p,
            },
            Vec::new(),
        );
    }

    // Step 0 -> 1: send direct children at layer 1 (`2` nodes: index 0 and index 1):
    let layer1_vals: Vec<[u64; 4]> = (0..c)
        .map(|ell| {
            [
                p_layers[1][ell][0],
                p_layers[1][ell][1],
                q_layers[1][ell][0],
                q_layers[1][ell][1],
            ]
        })
        .collect();
    for v in &layer1_vals {
        tr.absorb_u64s(v);
    }
    let z0 = tr.squeeze_fp(fp, 1);
    let mut z_point = vec![z0];

    let mut layers_out = Vec::with_capacity(depth.saturating_sub(1));

    // Layers k = 1 .. depth - 1 (reducing k-var claim at layer k to (k+1)-var claim at layer k+1):
    // Note on indexing: in `build_fraction_tree_layers`, parent `x` has children `2*x` (child bit = 0,
    // which is the LEAST-significant bit `b = 0` of `2*x + bit`!) and `2*x + 1` (child bit = 1)!
    // Let's keep bit ordering 100% consistent:
    // At layer `k` (`2^k` nodes), node index `x in 0..2^k` has binary bits `(x_0, ..., x_{k-1})` (`x = sum 2^b x_b`).
    // Its children in layer `k + 1` are `2*x + child_bit` (`child_bit in {0, 1}`), which has binary bits
    // `(child_bit, x_0, ..., x_{k-1})`!
    // Therefore, folding `child_bit` at `r_child` prepends `r_child` at bit `0`: `z_next = [r_child, r_0, ..., r_{k-1}]`!
    for k in 1..depth {
        let m_len = 1usize << k;
        let lam_p: Vec<u64> = (0..c)
            .map(|ell| tr.squeeze_fp(fp, 100 + ell as u64))
            .collect();
        let lam_q: Vec<u64> = (0..c)
            .map(|ell| tr.squeeze_fp(fp, 200 + ell as u64))
            .collect();

        let mut eq_tbl = build_eq_le(fp, &z_point);
        let mut p_left: Vec<Vec<u64>> = Vec::with_capacity(c);
        let mut p_right: Vec<Vec<u64>> = Vec::with_capacity(c);
        let mut q_left: Vec<Vec<u64>> = Vec::with_capacity(c);
        let mut q_right: Vec<Vec<u64>> = Vec::with_capacity(c);

        for ell in 0..c {
            let pl_src = &p_layers[k + 1][ell];
            let ql_src = &q_layers[k + 1][ell];
            if m_len >= 8192 {
                let pl: Vec<u64> = (0..m_len).into_par_iter().map(|x| pl_src[2 * x]).collect();
                let pr: Vec<u64> = (0..m_len)
                    .into_par_iter()
                    .map(|x| pl_src[2 * x + 1])
                    .collect();
                let ql: Vec<u64> = (0..m_len).into_par_iter().map(|x| ql_src[2 * x]).collect();
                let qr: Vec<u64> = (0..m_len)
                    .into_par_iter()
                    .map(|x| ql_src[2 * x + 1])
                    .collect();
                p_left.push(pl);
                p_right.push(pr);
                q_left.push(ql);
                q_right.push(qr);
            } else {
                let mut pl = Vec::with_capacity(m_len);
                let mut pr = Vec::with_capacity(m_len);
                let mut ql = Vec::with_capacity(m_len);
                let mut qr = Vec::with_capacity(m_len);
                for x in 0..m_len {
                    pl.push(pl_src[2 * x]);
                    pr.push(pl_src[2 * x + 1]);
                    ql.push(ql_src[2 * x]);
                    qr.push(ql_src[2 * x + 1]);
                }
                p_left.push(pl);
                p_right.push(pr);
                q_left.push(ql);
                q_right.push(qr);
            }
        }

        let mut sumcheck_rounds = Vec::with_capacity(k);
        let mut r_vars = Vec::with_capacity(k);
        let mut cur_len = m_len;

        // Fold variables b = 0 .. k - 1 (stride 1 at each step since pairs `(2*u, 2*u + 1)` vary in lowest remaining bit!):
        for round in 0..k {
            let half = cur_len / 2;
            // Compute exact cubic coefficients [k0, k1, k2, k3] over u in 0..half:
            let compute_pair = |u: usize| -> [u64; 4] {
                let e0 = eq_tbl[2 * u];
                let e1 = eq_tbl[2 * u + 1];
                let de = fp.sub(e1, e0);

                let mut s0 = 0u64;
                let mut s1 = 0u64;
                let mut s2 = 0u64;
                for ell in 0..c {
                    let (a0, a1) = (p_left[ell][2 * u], p_left[ell][2 * u + 1]);
                    let (b0, b1) = (q_right[ell][2 * u], q_right[ell][2 * u + 1]);
                    let (c0, c1) = (p_right[ell][2 * u], p_right[ell][2 * u + 1]);
                    let (d0, d1) = (q_left[ell][2 * u], q_left[ell][2 * u + 1]);
                    let da = fp.sub(a1, a0);
                    let db = fp.sub(b1, b0);
                    let dc_v = fp.sub(c1, c0);
                    let dd = fp.sub(d1, d0);

                    // P term: a*b + c*d
                    let p_c0 = fp.red128(a0 as u128 * b0 as u128 + c0 as u128 * d0 as u128);
                    let p_c1 = fp.red128(
                        a0 as u128 * db as u128
                            + da as u128 * b0 as u128
                            + c0 as u128 * dd as u128
                            + dc_v as u128 * d0 as u128,
                    );
                    let p_c2 = fp.red128(da as u128 * db as u128 + dc_v as u128 * dd as u128);

                    // Q term: q_left * q_right = d * b
                    let q_c0 = fp.mul(d0, b0);
                    let q_c1 = fp.red128(d0 as u128 * db as u128 + dd as u128 * b0 as u128);
                    let q_c2 = fp.mul(dd, db);

                    let lp = lam_p[ell] as u128;
                    let lq = lam_q[ell] as u128;
                    s0 = fp.add(s0, fp.red128(lp * p_c0 as u128 + lq * q_c0 as u128));
                    s1 = fp.add(s1, fp.red128(lp * p_c1 as u128 + lq * q_c1 as u128));
                    s2 = fp.add(s2, fp.red128(lp * p_c2 as u128 + lq * q_c2 as u128));
                }

                let k0 = fp.mul(e0, s0);
                let k1 = fp.red128(e0 as u128 * s1 as u128 + de as u128 * s0 as u128);
                let k2 = fp.red128(e0 as u128 * s2 as u128 + de as u128 * s1 as u128);
                let k3 = fp.mul(de, s2);
                [k0, k1, k2, k3]
            };

            let poly = if half >= 2048 {
                (0..half).into_par_iter().map(compute_pair).reduce(
                    || [0u64; 4],
                    |acc, x| {
                        [
                            fp.add(acc[0], x[0]),
                            fp.add(acc[1], x[1]),
                            fp.add(acc[2], x[2]),
                            fp.add(acc[3], x[3]),
                        ]
                    },
                )
            } else {
                let mut acc = [0u64; 4];
                for u in 0..half {
                    let x = compute_pair(u);
                    for i in 0..4 {
                        acc[i] = fp.add(acc[i], x[i]);
                    }
                }
                acc
            };

            tr.absorb_u64s(&poly);
            let r_i = tr.squeeze_fp(fp, 1000 + round as u64);
            sumcheck_rounds.push(poly);
            r_vars.push(r_i);

            // Fold tables in-place at r_i: `f(r_i) = f0 + r_i * (f1 - f0)`
            let fold_vec = |v: &mut Vec<u64>| {
                if half >= 4096 {
                    let next: Vec<u64> = (0..half)
                        .into_par_iter()
                        .map(|u| {
                            let f0 = v[2 * u];
                            let f1 = v[2 * u + 1];
                            fp.add(f0, fp.mul(r_i, fp.sub(f1, f0)))
                        })
                        .collect();
                    *v = next;
                } else {
                    for u in 0..half {
                        let f0 = v[2 * u];
                        let f1 = v[2 * u + 1];
                        v[u] = fp.add(f0, fp.mul(r_i, fp.sub(f1, f0)));
                    }
                    v.truncate(half);
                }
            };
            fold_vec(&mut eq_tbl);
            for ell in 0..c {
                fold_vec(&mut p_left[ell]);
                fold_vec(&mut p_right[ell]);
                fold_vec(&mut q_left[ell]);
                fold_vec(&mut q_right[ell]);
            }
            cur_len = half;
        }

        let child_evals: Vec<[u64; 4]> = (0..c)
            .map(|ell| {
                [
                    p_left[ell][0],
                    p_right[ell][0],
                    q_left[ell][0],
                    q_right[ell][0],
                ]
            })
            .collect();
        for ce in &child_evals {
            tr.absorb_u64s(ce);
        }
        let r_child = tr.squeeze_fp(fp, 2000 + k as u64);
        let mut z_next = Vec::with_capacity(k + 1);
        z_next.push(r_child);
        z_next.extend_from_slice(&r_vars);
        z_point = z_next;
        layers_out.push(GkrLayerProof {
            sumcheck_rounds,
            child_evals,
        });
    }

    let leaf_payload_eval = eval_mle_le(fp, leaf_payload_padded, &z_point);
    tr.absorb_u64s(&[leaf_payload_eval]);

    (
        FractionTreeProof {
            depth,
            active_len,
            roots,
            layer1_vals,
            layers: layers_out,
            leaf_payload_eval,
        },
        z_point,
    )
}

/// Verify a single `c`-challenge binary fraction tree proof and return `(z_leaf, p_leaf_claims, q_leaf_claims)`.
fn verify_single_tree(
    fp: &FastPrime61,
    tr: &mut FsTranscript,
    proof: &FractionTreeProof,
    c: usize,
) -> Result<VerifiedTreeClaims, String> {
    if proof.roots.len() != c {
        return Err("FractionTreeProof root count mismatch".into());
    }
    for r in &proof.roots {
        if r[0] >= fp.p || r[1] >= fp.p {
            return Err("root field residue out of range".into());
        }
        if r[1] == 0 {
            return Err("LogUp-GKR root denominator Q_root == 0 (pole rejected)".into());
        }
        tr.absorb_u64s(r);
    }

    if proof.depth == 0 {
        let p_claims = proof.roots.iter().map(|r| r[0]).collect();
        let q_claims = proof.roots.iter().map(|r| r[1]).collect();
        return Ok((Vec::new(), p_claims, q_claims));
    }

    if proof.layer1_vals.len() != c || proof.layers.len() != proof.depth - 1 {
        return Err("FractionTreeProof layer shape mismatch".into());
    }
    for (ell, v) in proof.layer1_vals.iter().enumerate() {
        let [pl, pr, ql, qr] = *v;
        if pl >= fp.p || pr >= fp.p || ql >= fp.p || qr >= fp.p {
            return Err("layer1_vals residue out of range".into());
        }
        let want_p = fp.red128(pl as u128 * qr as u128 + pr as u128 * ql as u128);
        let want_q = fp.mul(ql, qr);
        if want_p != proof.roots[ell][0] || want_q != proof.roots[ell][1] {
            return Err(format!(
                "GKR root 0->1 fraction check failed at challenge {ell}"
            ));
        }
        tr.absorb_u64s(v);
    }
    let z0 = tr.squeeze_fp(fp, 1);
    let mut z_point = vec![z0];
    let mut cur_p: Vec<u64> = (0..c)
        .map(|ell| {
            let [pl, pr, _, _] = proof.layer1_vals[ell];
            fp.add(pl, fp.mul(z0, fp.sub(pr, pl)))
        })
        .collect();
    let mut cur_q: Vec<u64> = (0..c)
        .map(|ell| {
            let [_, _, ql, qr] = proof.layer1_vals[ell];
            fp.add(ql, fp.mul(z0, fp.sub(qr, ql)))
        })
        .collect();

    for (idx, layer) in proof.layers.iter().enumerate() {
        let k = idx + 1;
        if layer.sumcheck_rounds.len() != k || layer.child_evals.len() != c {
            return Err(format!("GKR layer {k} round/eval length mismatch"));
        }
        let lam_p: Vec<u64> = (0..c)
            .map(|ell| tr.squeeze_fp(fp, 100 + ell as u64))
            .collect();
        let lam_q: Vec<u64> = (0..c)
            .map(|ell| tr.squeeze_fp(fp, 200 + ell as u64))
            .collect();

        let mut running_claim = 0u64;
        for ell in 0..c {
            running_claim = fp.add(
                running_claim,
                fp.red128(
                    lam_p[ell] as u128 * cur_p[ell] as u128
                        + lam_q[ell] as u128 * cur_q[ell] as u128,
                ),
            );
        }

        let mut r_vars = Vec::with_capacity(k);
        for (round, poly) in layer.sumcheck_rounds.iter().enumerate() {
            if poly.iter().any(|&v| v >= fp.p) {
                return Err("sumcheck coefficient out of field range".into());
            }
            // g(0) = k0; g(1) = k0 + k1 + k2 + k3
            let g0 = poly[0];
            let g1 = fp.add(fp.add(poly[0], poly[1]), fp.add(poly[2], poly[3]));
            if fp.add(g0, g1) != running_claim {
                return Err(format!(
                    "GKR sumcheck round {round} at layer {k} failed g(0)+g(1)==claim"
                ));
            }
            tr.absorb_u64s(poly);
            let r_i = tr.squeeze_fp(fp, 1000 + round as u64);
            r_vars.push(r_i);
            // Horner eval k0 + r*(k1 + r*(k2 + r*k3)):
            let mut ev = poly[3];
            ev = fp.add(poly[2], fp.mul(r_i, ev));
            ev = fp.add(poly[1], fp.mul(r_i, ev));
            ev = fp.add(poly[0], fp.mul(r_i, ev));
            running_claim = ev;
        }

        // Factored terminal check (`scChain_cubicHonest_final`):
        let mut eq_zr = 1u64;
        for (&zb, &rb) in z_point.iter().zip(r_vars.iter()) {
            // eq(zb, rb) = (1 - zb)(1 - rb) + zb * rb
            let t0 = fp.mul(fp.sub(1, zb), fp.sub(1, rb));
            let t1 = fp.mul(zb, rb);
            eq_zr = fp.mul(eq_zr, fp.add(t0, t1));
        }

        let mut inner_sum = 0u64;
        for ell in 0..c {
            let [pl, pr, ql, qr] = layer.child_evals[ell];
            if pl >= fp.p || pr >= fp.p || ql >= fp.p || qr >= fp.p {
                return Err("child_evals residue out of range".into());
            }
            let p_term = fp.red128(pl as u128 * qr as u128 + pr as u128 * ql as u128);
            let q_term = fp.mul(ql, qr);
            inner_sum = fp.add(
                inner_sum,
                fp.red128(
                    lam_p[ell] as u128 * p_term as u128 + lam_q[ell] as u128 * q_term as u128,
                ),
            );
            tr.absorb_u64s(&layer.child_evals[ell]);
        }
        if running_claim != fp.mul(eq_zr, inner_sum) {
            return Err(format!("GKR layer {k} factored terminal check failed"));
        }

        let r_child = tr.squeeze_fp(fp, 2000 + k as u64);
        for ell in 0..c {
            let [pl, pr, ql, qr] = layer.child_evals[ell];
            cur_p[ell] = fp.add(pl, fp.mul(r_child, fp.sub(pr, pl)));
            cur_q[ell] = fp.add(ql, fp.mul(r_child, fp.sub(qr, ql)));
        }
        let mut z_next = Vec::with_capacity(k + 1);
        z_next.push(r_child);
        z_next.extend_from_slice(&r_vars);
        z_point = z_next;
    }

    if proof.leaf_payload_eval >= fp.p {
        return Err("leaf_payload_eval out of range".into());
    }
    tr.absorb_u64s(&[proof.leaf_payload_eval]);
    Ok((z_point, cur_p, cur_q))
}

/// Prove that every element in `lookup_entries` lies in `[0, 2^20)` via `D1b` LogUp-GKR + `ProveKit v2`
/// subdomain multiplicity commitment.
pub fn prove_logup_gkr(
    fp: &FastPrime61,
    lookup_entries: &[u64],
    config: LogUpConfig,
    context_digest: &[u8; 32],
) -> Result<(LogUpGkrProof, Vec<u64>), String> {
    let mults = count_multiplicities_parallel(lookup_entries)?;
    let proof = prove_logup_gkr_with_mults(fp, lookup_entries, &mults, config, context_digest);
    Ok((proof, mults))
}

/// Lower-level prover taking explicit `mults` (also used in adversarial falsifiers where a cheating
/// prover supplies arbitrary `mults` for out-of-range witness digits).
pub fn prove_logup_gkr_with_mults(
    fp: &FastPrime61,
    lookup_entries: &[u64],
    mults: &[u64],
    config: LogUpConfig,
    context_digest: &[u8; 32],
) -> LogUpGkrProof {
    assert_eq!(mults.len(), TABLE_SIZE);
    let c = config.num_challenges();
    let mult_commitment = commit_multiplicities(mults);

    let mut tr = FsTranscript::new("LOGUP_RANGE20", fp.p, context_digest);
    tr.absorb_u64s(&[lookup_entries.len() as u64, c as u64]);
    tr.absorb_bytes(&mult_commitment);

    let alphas: Vec<u64> = (0..c).map(|ell| tr.squeeze_fp(fp, ell as u64)).collect();

    // Partition witness entries into chunks:
    let chunk_cap = match config {
        LogUpConfig::BatchedC3 { chunk_log2 } => 1usize << chunk_log2,
        LogUpConfig::MonolithicC4 | LogUpConfig::MonolithicC5 => {
            lookup_entries.len().max(2).next_power_of_two()
        }
    };
    let chunks: Vec<&[u64]> = if lookup_entries.is_empty() {
        vec![&[]]
    } else {
        lookup_entries.chunks(chunk_cap).collect()
    };

    // Build AND prove each witness fraction tree in parallel on forked sub-transcripts,
    // immediately dropping per-tree layer buffers so peak RAM stays O(threads * chunk_cap)!
    let witness_trees: Vec<FractionTreeProof> = chunks
        .par_iter()
        .enumerate()
        .map(|(b_idx, ch)| {
            let active = ch.len();
            let padded_len = active.max(2).next_power_of_two();
            let depth = padded_len.trailing_zeros() as usize;
            let mut f_pad = vec![0u64; padded_len];
            for (i, &v) in ch.iter().enumerate() {
                f_pad[i] = v % fp.p;
            }
            let mut leaf_p = Vec::with_capacity(c);
            let mut leaf_q = Vec::with_capacity(c);
            for &alpha in &alphas {
                let mut lp = vec![0u64; padded_len];
                let mut lq = vec![1u64; padded_len];
                for i in 0..active {
                    lp[i] = 1;
                    lq[i] = fp.sub(alpha, f_pad[i]);
                }
                leaf_p.push(lp);
                leaf_q.push(lq);
            }
            let (p_layers, q_layers) = build_fraction_tree_layers(fp, leaf_p, leaf_q, depth);
            let mut sub_tr = tr.fork_sub("WIT_TREE", b_idx as u64);
            let (prf, _) =
                prove_single_tree(fp, &mut sub_tr, &p_layers, &q_layers, &f_pad, active, depth);
            prf
        })
        .collect();

    // Build and prove the single shared `2^20` Table Tree in parallel:
    let mut tab_leaf_p = Vec::with_capacity(c);
    let mut tab_leaf_q = Vec::with_capacity(c);
    let mults_mod_p: Vec<u64> = mults.iter().map(|&m| m % fp.p).collect();
    for &alpha in &alphas {
        let lp = mults_mod_p.clone();
        let lq: Vec<u64> = (0..TABLE_SIZE as u64)
            .into_par_iter()
            .map(|j| fp.sub(alpha, j))
            .collect();
        tab_leaf_p.push(lp);
        tab_leaf_q.push(lq);
    }
    let (tab_p_layers, tab_q_layers) =
        build_fraction_tree_layers(fp, tab_leaf_p, tab_leaf_q, TABLE_LOG2);
    let mut tab_tr = tr.fork_sub("TAB_TREE", 0);
    let (table_tree, _) = prove_single_tree(
        fp,
        &mut tab_tr,
        &tab_p_layers,
        &tab_q_layers,
        &mults_mod_p,
        TABLE_SIZE,
        TABLE_LOG2,
    );

    LogUpGkrProof {
        config,
        total_lookups: lookup_entries.len(),
        mult_commitment,
        witness_trees,
        table_tree,
    }
}

/// Verify a `D1b` LogUp-GKR proof.
/// - When `witness_and_mults` is `Some((lookup_entries, mults))`, also checks the commitment root
///   `mult_commitment == commit_multiplicities(mults)` and discharges the terminal MLE openings
///   `f_pad(z_w)` and `m(z_tab)` directly against the vectors.
/// - When `witness_and_mults` is `None` (succinct PCS-oracle verifier mode), verifies the entire
///   GKR sumcheck chain, pole guards, `O(log M)` prefix selectors, `O(20)` table identity MLE, and
///   root rational fraction balance in sub-millisecond time!
pub fn verify_logup_gkr(
    fp: &FastPrime61,
    proof: &LogUpGkrProof,
    context_digest: &[u8; 32],
    witness_and_mults: Option<(&[u64], &[u64])>,
) -> Result<(), String> {
    let c = proof.config.num_challenges();
    if let Some((entries, mults)) = witness_and_mults {
        if entries.len() != proof.total_lookups {
            return Err("total_lookups length mismatch vs witness".into());
        }
        if mults.len() != TABLE_SIZE {
            return Err("multiplicity table size != 2^20".into());
        }
        if commit_multiplicities(mults) != proof.mult_commitment {
            return Err("ProveKit v2 multiplicity commitment mismatch".into());
        }
    }

    let mut tr = FsTranscript::new("LOGUP_RANGE20", fp.p, context_digest);
    tr.absorb_u64s(&[proof.total_lookups as u64, c as u64]);
    tr.absorb_bytes(&proof.mult_commitment);
    let alphas: Vec<u64> = (0..c).map(|ell| tr.squeeze_fp(fp, ell as u64)).collect();

    let chunk_cap = match proof.config {
        LogUpConfig::BatchedC3 { chunk_log2 } => 1usize << chunk_log2,
        LogUpConfig::MonolithicC4 | LogUpConfig::MonolithicC5 => {
            proof.total_lookups.max(2).next_power_of_two()
        }
    };

    // 1. Verify all witness fraction trees in parallel and accumulate active count + root rational sums:
    let per_tree_res: Result<Vec<(usize, Vec<u64>)>, String> = proof
        .witness_trees
        .par_iter()
        .enumerate()
        .map(|(b_idx, w_prf)| {
            let mut sub_tr = tr.fork_sub("WIT_TREE", b_idx as u64);
            let (z_w, p_claims, q_claims) = verify_single_tree(fp, &mut sub_tr, w_prf, c)?;
            let sel_ev = eval_prefix_selector_le(fp, w_prf.active_len, w_prf.depth, &z_w);
            let mut fracs = vec![0u64; c];
            for ell in 0..c {
                if p_claims[ell] != sel_ev {
                    return Err(format!("witness tree {b_idx} leaf P_ell != sel_MLE"));
                }
                let want_q = fp.sub(
                    fp.add(fp.mul(fp.sub(alphas[ell], 1), sel_ev), 1),
                    w_prf.leaf_payload_eval,
                );
                if q_claims[ell] != want_q {
                    return Err(format!(
                        "witness tree {b_idx} leaf Q_ell != (alpha-1)*sel + 1 - f_MLE"
                    ));
                }
                fracs[ell] = fp.mul(w_prf.roots[ell][0], fp.inv(w_prf.roots[ell][1]));
            }
            if let Some((entries, _)) = witness_and_mults {
                let start = b_idx * chunk_cap;
                let end = (start + w_prf.active_len).min(entries.len());
                let slice = if entries.is_empty() {
                    &[]
                } else {
                    &entries[start..end]
                };
                let padded_len = 1usize << w_prf.depth;
                let mut f_pad = vec![0u64; padded_len];
                for (i, &v) in slice.iter().enumerate() {
                    f_pad[i] = v % fp.p;
                }
                let actual_f_ev = eval_mle_le(fp, &f_pad, &z_w);
                if actual_f_ev != w_prf.leaf_payload_eval {
                    return Err(format!("witness tree {b_idx} Stage-1 MLE opening mismatch"));
                }
            }
            Ok((w_prf.active_len, fracs))
        })
        .collect();
    let per_tree_res = per_tree_res?;

    let mut accounted_lookups = 0usize;
    let mut wit_rational_sum = vec![0u64; c];
    for (act, fracs) in per_tree_res {
        accounted_lookups += act;
        for ell in 0..c {
            wit_rational_sum[ell] = fp.add(wit_rational_sum[ell], fracs[ell]);
        }
    }

    if accounted_lookups != proof.total_lookups {
        return Err("witness tree active_len sum != total_lookups".into());
    }

    // 2. Verify the shared 2^20 Table Tree:
    if proof.table_tree.depth != TABLE_LOG2 || proof.table_tree.active_len != TABLE_SIZE {
        return Err("table tree depth/size != 2^20".into());
    }
    let mut tab_tr = tr.fork_sub("TAB_TREE", 0);
    let (z_tab, tab_p_claims, tab_q_claims) =
        verify_single_tree(fp, &mut tab_tr, &proof.table_tree, c)?;
    let id_ev = eval_table_identity_le(fp, &z_tab);
    for ell in 0..c {
        if tab_p_claims[ell] != proof.table_tree.leaf_payload_eval {
            return Err("table tree leaf P_ell != m(z_tab)".into());
        }
        let want_tab_q = fp.sub(alphas[ell], id_ev);
        if tab_q_claims[ell] != want_tab_q {
            return Err("table tree leaf Q_ell != alpha_ell - id(z_tab)".into());
        }
        let tab_frac = fp.mul(
            proof.table_tree.roots[ell][0],
            fp.inv(proof.table_tree.roots[ell][1]),
        );
        if wit_rational_sum[ell] != tab_frac {
            return Err(format!(
                "LogUp-GKR rational sum balance failed at challenge {ell} (out-of-range digit or bad multiplicity!)"
            ));
        }
    }

    if let Some((_, mults)) = witness_and_mults {
        let mults_mod_p: Vec<u64> = mults.iter().map(|&m| m % fp.p).collect();
        let actual_m_ev = eval_mle_le(fp, &mults_mod_p, &z_tab);
        if actual_m_ev != proof.table_tree.leaf_payload_eval {
            return Err("table tree multiplicity MLE opening mismatch".into());
        }
    }

    Ok(())
}

// ================================================================================================
// Quintic `Ext5` (`|F_{p^5}| > 2^{304.99}`) + `Digest400` `D1b` LogUp-GKR (`>= 280`-bit RBR / `>= 140`-bit QROM)
// ================================================================================================

/// One layer of a quintic `Ext5` GKR fraction-tree proof (`k >= 1` variables -> `k + 1` variables).
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct GkrLayerExt5Proof {
    /// Degree-3 sumcheck round polynomials `[k0, k1, k2, k3]` over `Ext5` for each of the `k` variables.
    pub sumcheck_rounds: Vec<[Ext5; 4]>,
    /// Terminal child evaluations `[p_l, p_r, q_l, q_r]` over `Ext5`.
    pub child_evals: [Ext5; 4],
}

/// Complete quintic `Ext5` GKR proof for one binary fraction tree of depth `depth` (`2^depth` leaves).
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct FractionTreeExt5Proof {
    pub depth: usize,
    pub active_len: usize,
    /// Root numerator & denominator `[P_0, Q_0]` over `Ext5`.
    pub root: [Ext5; 2],
    /// Direct children `[P_L, P_R, Q_L, Q_R]` of the root (`0 -> 1` step) over `Ext5`.
    pub layer1_vals: [Ext5; 4],
    /// Degree-3 GKR sumchecks for layers `1 -> 2`, ..., `(depth - 1) -> depth`.
    pub layers: Vec<GkrLayerExt5Proof>,
    /// Final multilinear evaluation of the base-field leaf payload at `z_leaf in Ext5^depth`.
    pub leaf_payload_eval: Ext5,
}

/// Complete Quintic `Ext5` `D1b` LogUp-GKR + `Digest400` (`SHA-512/400`) Multiplicity Proof.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct LogUpExt5Proof {
    pub total_lookups: usize,
    pub mult_commitment: Digest400,
    pub witness_trees: Vec<FractionTreeExt5Proof>,
    pub table_tree: FractionTreeExt5Proof,
}

/// Compute 400-bit (`50`-byte `SHA-512/400`) commitment root of `mults[0..2^20]` in parallel.
pub fn commit_multiplicities_400(mults: &[u64]) -> Digest400 {
    assert_eq!(mults.len(), TABLE_SIZE);
    let chunk_hashes: Vec<Digest400> = mults
        .par_chunks(4096)
        .enumerate()
        .map(|(idx, ch)| {
            let mut h = Sha512::new();
            h.update(b"PKV3_SUBDOMAIN_M20_512|");
            h.update((idx as u32).to_le_bytes());
            for &v in ch {
                h.update(v.to_le_bytes());
            }
            finalize_sha512_400(h)
        })
        .collect();
    let mut root_h = Sha512::new();
    root_h.update(b"PKV3_ROOT_512|");
    for ch in &chunk_hashes {
        root_h.update(ch);
    }
    finalize_sha512_400(root_h)
}

#[inline]
fn dot_ext5_base_logup(fp: &FastPrime61, eq_ext: &[Ext5], base_slice: &[u64]) -> Ext5 {
    let len = base_slice.len().min(eq_ext.len());
    let mut acc = [0u64; 5];
    for (ce, cb) in eq_ext[..len].chunks(16).zip(base_slice[..len].chunks(16)) {
        let mut s = [0u128; 5];
        for (e, &v) in ce.iter().zip(cb.iter()) {
            if v != 0 {
                let vu = (v % fp.p) as u128;
                s[0] += (e[0] as u128) * vu;
                s[1] += (e[1] as u128) * vu;
                s[2] += (e[2] as u128) * vu;
                s[3] += (e[3] as u128) * vu;
                s[4] += (e[4] as u128) * vu;
            }
        }
        for k in 0..5 {
            acc[k] = fp.add(acc[k], fp.red128(s[k]));
        }
    }
    acc
}

/// Evaluate `mle(slice_u64, z)` over `Ext5` (`z in Ext5^d`, zero-padded up to `padded_len = 2^d`) in parallel
/// without allocating a padded `Ext5` table!
pub fn eval_mle_le_ext5(ef: &Ext5Field, slice_u64: &[u64], padded_len: usize, z: &[Ext5]) -> Ext5 {
    assert_eq!(padded_len, 1usize << z.len());
    let fp = &ef.fp;
    if z.is_empty() {
        return ef.from_base(slice_u64.first().copied().unwrap_or(0));
    }
    if z.len() <= 13 {
        let eq = ef.build_eq_le(z);
        return dot_ext5_base_logup(fp, &eq, slice_u64);
    }
    let lo_bits = z.len() / 2;
    let eq_lo = ef.build_eq_le(&z[..lo_bits]);
    let eq_hi = ef.build_eq_le(&z[lo_bits..]);
    let lo_len = 1usize << lo_bits;
    let active_chunks = slice_u64.len().div_ceil(lo_len);
    let hi_vals: Vec<Ext5> = (0..active_chunks)
        .into_par_iter()
        .map(|ci| {
            let st = ci * lo_len;
            let end = (st + lo_len).min(slice_u64.len());
            dot_ext5_base_logup(fp, &eq_lo, &slice_u64[st..end])
        })
        .collect();
    let mut total = ef.zero();
    for (ci, &hv) in hi_vals.iter().enumerate() {
        total = ef.add(total, ef.mul(hv, eq_hi[ci]));
    }
    total
}

/// `O(d)` closed-form verifier evaluation of `sel_{[0, active_len)}(z_0..z_{d-1})` over `Ext5`.
pub fn eval_prefix_selector_le_ext5(
    ef: &Ext5Field,
    active_len: usize,
    depth: usize,
    z: &[Ext5],
) -> Ext5 {
    assert_eq!(z.len(), depth);
    if depth == 0 {
        return if active_len >= 1 { ef.one() } else { ef.zero() };
    }
    let full = 1usize << depth;
    if active_len >= full {
        return ef.one();
    }
    if active_len == 0 {
        return ef.zero();
    }
    let one = ef.one();
    let mut suf = vec![one; depth + 1];
    for b in (0..depth).rev() {
        let bit = (active_len >> b) & 1;
        let term = if bit == 1 { z[b] } else { ef.sub(one, z[b]) };
        suf[b] = ef.mul(suf[b + 1], term);
    }
    let mut acc = ef.zero();
    for b in 0..depth {
        if ((active_len >> b) & 1) == 1 {
            acc = ef.add(acc, ef.mul(ef.sub(one, z[b]), suf[b + 1]));
        }
    }
    acc
}

/// `O(20)` closed-form verifier evaluation of `id(z_0..z_{19}) = sum_{b=0}^{19} 2^b z_b` over `Ext5`.
pub fn eval_table_identity_le_ext5(ef: &Ext5Field, z: &[Ext5]) -> Ext5 {
    let mut acc = ef.zero();
    let mut pw2 = 1u64;
    for &zb in z {
        acc = ef.add(acc, ef.scale(zb, pw2));
        pw2 = ef.fp.add(pw2, pw2);
    }
    acc
}

/// Build upper fraction-tree layers `0 ..= depth - 1` directly from base-field `payload_slice`
/// (`is_table == false` => witness `1 / (alpha - f[i])`; `is_table == true` => table `mults[j] / (alpha - j)`),
/// saving `1.34 GiB` of leaf layer RAM at `depth = 24`!
fn build_fraction_tree_upper_ext5(
    ef: &Ext5Field,
    alpha: Ext5,
    payload_slice: &[u64],
    active: usize,
    depth: usize,
    is_table: bool,
) -> (Vec<Vec<Ext5>>, Vec<Vec<Ext5>>) {
    assert!(depth >= 1);
    let fp = &ef.fp;
    let half_leaf = 1usize << (depth - 1);
    let two_alpha = ef.add(alpha, alpha);
    let alpha_sq = ef.mul(alpha, alpha);

    let (p_d1, q_d1): (Vec<Ext5>, Vec<Ext5>) = (0..half_leaf)
        .into_par_iter()
        .map(|x| {
            let i0 = 2 * x;
            let i1 = i0 + 1;
            if is_table {
                let m0 = payload_slice[i0] % fp.p;
                let m1 = payload_slice[i1] % fp.p;
                let v0 = i0 as u64;
                let v1 = i1 as u64;
                let m_sum = fp.add(m0, m1);
                let cross = fp.red128(m0 as u128 * v1 as u128 + m1 as u128 * v0 as u128);
                let p = ef.sub(ef.scale(alpha, m_sum), [cross, 0, 0, 0, 0]);
                let v_sum = fp.add(v0, v1);
                let v_prod = fp.mul(v0, v1);
                let q = ef.add(
                    ef.sub(alpha_sq, ef.scale(alpha, v_sum)),
                    [v_prod, 0, 0, 0, 0],
                );
                (p, q)
            } else if i1 < active {
                let v0 = payload_slice[i0] % fp.p;
                let v1 = payload_slice[i1] % fp.p;
                let s = fp.add(v0, v1);
                let prod = fp.mul(v0, v1);
                let p = ef.sub(two_alpha, [s, 0, 0, 0, 0]);
                let q = ef.add(ef.sub(alpha_sq, ef.scale(alpha, s)), [prod, 0, 0, 0, 0]);
                (p, q)
            } else if i0 < active {
                let v0 = payload_slice[i0] % fp.p;
                (
                    ef.one(),
                    [fp.sub(alpha[0], v0), alpha[1], alpha[2], alpha[3], alpha[4]],
                )
            } else {
                (ef.zero(), ef.one())
            }
        })
        .unzip();

    let mut p_upper = vec![Vec::new(); depth];
    let mut q_upper = vec![Vec::new(); depth];
    p_upper[depth - 1] = p_d1;
    q_upper[depth - 1] = q_d1;

    for lvl in (1..depth).rev() {
        let half = 1usize << (lvl - 1);
        let pl = &p_upper[lvl];
        let ql = &q_upper[lvl];
        let (np, nq): (Vec<Ext5>, Vec<Ext5>) = if half >= 1024 {
            (0..half)
                .into_par_iter()
                .map(|x| {
                    let (p0, p1) = (pl[2 * x], pl[2 * x + 1]);
                    let (q0, q1) = (ql[2 * x], ql[2 * x + 1]);
                    (ef.add(ef.mul(p0, q1), ef.mul(p1, q0)), ef.mul(q0, q1))
                })
                .unzip()
        } else {
            (0..half)
                .map(|x| {
                    let (p0, p1) = (pl[2 * x], pl[2 * x + 1]);
                    let (q0, q1) = (ql[2 * x], ql[2 * x + 1]);
                    (ef.add(ef.mul(p0, q1), ef.mul(p1, q0)), ef.mul(q0, q1))
                })
                .unzip()
        };
        p_upper[lvl - 1] = np;
        q_upper[lvl - 1] = nq;
    }
    (p_upper, q_upper)
}

#[allow(clippy::too_many_arguments)]
fn prove_single_tree_ext5(
    ef: &Ext5Field,
    alpha: Ext5,
    tr: &mut PcsTranscript512,
    p_upper: &[Vec<Ext5>],
    q_upper: &[Vec<Ext5>],
    payload_slice: &[u64],
    active: usize,
    depth: usize,
    is_table: bool,
) -> (FractionTreeExt5Proof, Vec<Ext5>) {
    let fp = &ef.fp;
    let leaf_pq = |idx: usize| -> (Ext5, Ext5) {
        if is_table {
            let m = payload_slice[idx] % fp.p;
            (
                [m, 0, 0, 0, 0],
                [
                    fp.sub(alpha[0], idx as u64),
                    alpha[1],
                    alpha[2],
                    alpha[3],
                    alpha[4],
                ],
            )
        } else if idx < active {
            let v = payload_slice[idx] % fp.p;
            (
                ef.one(),
                [fp.sub(alpha[0], v), alpha[1], alpha[2], alpha[3], alpha[4]],
            )
        } else {
            (ef.zero(), ef.one())
        }
    };

    let root = [p_upper[0][0], q_upper[0][0]];
    tr.absorb_ext5(&root[0]);
    tr.absorb_ext5(&root[1]);

    let layer1_vals = if depth == 1 {
        let (pl, ql) = leaf_pq(0);
        let (pr, qr) = leaf_pq(1);
        [pl, pr, ql, qr]
    } else {
        [p_upper[1][0], p_upper[1][1], q_upper[1][0], q_upper[1][1]]
    };
    for v in &layer1_vals {
        tr.absorb_ext5(v);
    }
    let z0 = tr.squeeze_ext5(ef, 1);
    let mut z_point = vec![z0];
    let mut layers_out = Vec::with_capacity(depth.saturating_sub(1));

    let eval_cubic_pair = |e0: Ext5,
                           e1: Ext5,
                           a0: Ext5,
                           a1: Ext5,
                           b0: Ext5,
                           b1: Ext5,
                           c0: Ext5,
                           c1: Ext5,
                           d0: Ext5,
                           d1: Ext5,
                           lam_p: Ext5,
                           lam_q: Ext5|
     -> [Ext5; 4] {
        let de = ef.sub(e1, e0);
        let da = ef.sub(a1, a0);
        let db = ef.sub(b1, b0);
        let dc = ef.sub(c1, c0);
        let dd = ef.sub(d1, d0);

        let p_c0 = ef.add(ef.mul(a0, b0), ef.mul(c0, d0));
        let p_c1 = ef.add(
            ef.add(ef.mul(a0, db), ef.mul(da, b0)),
            ef.add(ef.mul(c0, dd), ef.mul(dc, d0)),
        );
        let p_c2 = ef.add(ef.mul(da, db), ef.mul(dc, dd));

        let q_c0 = ef.mul(d0, b0);
        let q_c1 = ef.add(ef.mul(d0, db), ef.mul(dd, b0));
        let q_c2 = ef.mul(dd, db);

        let s0 = ef.add(ef.mul(lam_p, p_c0), ef.mul(lam_q, q_c0));
        let s1 = ef.add(ef.mul(lam_p, p_c1), ef.mul(lam_q, q_c1));
        let s2 = ef.add(ef.mul(lam_p, p_c2), ef.mul(lam_q, q_c2));

        let k0 = ef.mul(e0, s0);
        let k1 = ef.add(ef.mul(e0, s1), ef.mul(de, s0));
        let k2 = ef.add(ef.mul(e0, s2), ef.mul(de, s1));
        let k3 = ef.mul(de, s2);
        [k0, k1, k2, k3]
    };

    for k in 1..depth {
        let m_len = 1usize << k;
        let lam_p = tr.squeeze_ext5(ef, 100);
        let lam_q = tr.squeeze_ext5(ef, 200);
        let mut eq_tbl = ef.build_eq_le(&z_point);
        let mut sumcheck_rounds = Vec::with_capacity(k);
        let mut r_vars = Vec::with_capacity(k);

        let (mut p_left, mut p_right, mut q_left, mut q_right, mut cur_len, start_round) =
            if k + 1 < depth {
                let pl_src = &p_upper[k + 1];
                let ql_src = &q_upper[k + 1];
                if m_len >= 4096 {
                    let pl: Vec<Ext5> = (0..m_len).into_par_iter().map(|x| pl_src[2 * x]).collect();
                    let pr: Vec<Ext5> = (0..m_len)
                        .into_par_iter()
                        .map(|x| pl_src[2 * x + 1])
                        .collect();
                    let ql: Vec<Ext5> = (0..m_len).into_par_iter().map(|x| ql_src[2 * x]).collect();
                    let qr: Vec<Ext5> = (0..m_len)
                        .into_par_iter()
                        .map(|x| ql_src[2 * x + 1])
                        .collect();
                    (pl, pr, ql, qr, m_len, 0usize)
                } else {
                    let mut pl = Vec::with_capacity(m_len);
                    let mut pr = Vec::with_capacity(m_len);
                    let mut ql = Vec::with_capacity(m_len);
                    let mut qr = Vec::with_capacity(m_len);
                    for x in 0..m_len {
                        pl.push(pl_src[2 * x]);
                        pr.push(pl_src[2 * x + 1]);
                        ql.push(ql_src[2 * x]);
                        qr.push(ql_src[2 * x + 1]);
                    }
                    (pl, pr, ql, qr, m_len, 0usize)
                }
            } else {
                // Stream Round 0 of bottom layer `k == depth - 1` directly from base-field leaves!
                let half0 = m_len / 2;
                let poly0 = if half0 >= 1024 {
                    (0..half0)
                        .into_par_iter()
                        .map(|u| {
                            let (a0, d0) = leaf_pq(4 * u);
                            let (c0, b0) = leaf_pq(4 * u + 1);
                            let (a1, d1) = leaf_pq(4 * u + 2);
                            let (c1, b1) = leaf_pq(4 * u + 3);
                            eval_cubic_pair(
                                eq_tbl[2 * u],
                                eq_tbl[2 * u + 1],
                                a0,
                                a1,
                                b0,
                                b1,
                                c0,
                                c1,
                                d0,
                                d1,
                                lam_p,
                                lam_q,
                            )
                        })
                        .reduce(
                            || [ef.zero(); 4],
                            |acc, x| {
                                [
                                    ef.add(acc[0], x[0]),
                                    ef.add(acc[1], x[1]),
                                    ef.add(acc[2], x[2]),
                                    ef.add(acc[3], x[3]),
                                ]
                            },
                        )
                } else {
                    let mut acc = [ef.zero(); 4];
                    for u in 0..half0 {
                        let (a0, d0) = leaf_pq(4 * u);
                        let (c0, b0) = leaf_pq(4 * u + 1);
                        let (a1, d1) = leaf_pq(4 * u + 2);
                        let (c1, b1) = leaf_pq(4 * u + 3);
                        let x = eval_cubic_pair(
                            eq_tbl[2 * u],
                            eq_tbl[2 * u + 1],
                            a0,
                            a1,
                            b0,
                            b1,
                            c0,
                            c1,
                            d0,
                            d1,
                            lam_p,
                            lam_q,
                        );
                        for i in 0..4 {
                            acc[i] = ef.add(acc[i], x[i]);
                        }
                    }
                    acc
                };
                for ck in &poly0 {
                    tr.absorb_ext5(ck);
                }
                let r_0 = tr.squeeze_ext5(ef, 1000);
                sumcheck_rounds.push(poly0);
                r_vars.push(r_0);

                eq_tbl = if half0 >= 2048 {
                    (0..half0)
                        .into_par_iter()
                        .map(|u| {
                            ef.add(
                                eq_tbl[2 * u],
                                ef.mul(r_0, ef.sub(eq_tbl[2 * u + 1], eq_tbl[2 * u])),
                            )
                        })
                        .collect()
                } else {
                    (0..half0)
                        .map(|u| {
                            ef.add(
                                eq_tbl[2 * u],
                                ef.mul(r_0, ef.sub(eq_tbl[2 * u + 1], eq_tbl[2 * u])),
                            )
                        })
                        .collect()
                };

                let fold_leaves: Vec<[Ext5; 4]> = (0..half0)
                    .into_par_iter()
                    .map(|u| {
                        let (pl0, ql0) = leaf_pq(4 * u);
                        let (pr0, qr0) = leaf_pq(4 * u + 1);
                        let (pl1, ql1) = leaf_pq(4 * u + 2);
                        let (pr1, qr1) = leaf_pq(4 * u + 3);
                        [
                            ef.add(pl0, ef.mul(r_0, ef.sub(pl1, pl0))),
                            ef.add(pr0, ef.mul(r_0, ef.sub(pr1, pr0))),
                            ef.add(ql0, ef.mul(r_0, ef.sub(ql1, ql0))),
                            ef.add(qr0, ef.mul(r_0, ef.sub(qr1, qr0))),
                        ]
                    })
                    .collect();
                let mut pl = Vec::with_capacity(half0);
                let mut pr = Vec::with_capacity(half0);
                let mut ql = Vec::with_capacity(half0);
                let mut qr = Vec::with_capacity(half0);
                for [a, b, c, d] in fold_leaves {
                    pl.push(a);
                    pr.push(b);
                    ql.push(c);
                    qr.push(d);
                }
                (pl, pr, ql, qr, half0, 1usize)
            };

        for round in start_round..k {
            let half = cur_len / 2;
            let poly = if half >= 1024 {
                (0..half)
                    .into_par_iter()
                    .map(|u| {
                        eval_cubic_pair(
                            eq_tbl[2 * u],
                            eq_tbl[2 * u + 1],
                            p_left[2 * u],
                            p_left[2 * u + 1],
                            q_right[2 * u],
                            q_right[2 * u + 1],
                            p_right[2 * u],
                            p_right[2 * u + 1],
                            q_left[2 * u],
                            q_left[2 * u + 1],
                            lam_p,
                            lam_q,
                        )
                    })
                    .reduce(
                        || [ef.zero(); 4],
                        |acc, x| {
                            [
                                ef.add(acc[0], x[0]),
                                ef.add(acc[1], x[1]),
                                ef.add(acc[2], x[2]),
                                ef.add(acc[3], x[3]),
                            ]
                        },
                    )
            } else {
                let mut acc = [ef.zero(); 4];
                for u in 0..half {
                    let x = eval_cubic_pair(
                        eq_tbl[2 * u],
                        eq_tbl[2 * u + 1],
                        p_left[2 * u],
                        p_left[2 * u + 1],
                        q_right[2 * u],
                        q_right[2 * u + 1],
                        p_right[2 * u],
                        p_right[2 * u + 1],
                        q_left[2 * u],
                        q_left[2 * u + 1],
                        lam_p,
                        lam_q,
                    );
                    for i in 0..4 {
                        acc[i] = ef.add(acc[i], x[i]);
                    }
                }
                acc
            };
            for ck in &poly {
                tr.absorb_ext5(ck);
            }
            let r_i = tr.squeeze_ext5(ef, 1000 + round as u64);
            sumcheck_rounds.push(poly);
            r_vars.push(r_i);

            let fold_vec = |v: &mut Vec<Ext5>| {
                if half >= 2048 {
                    *v = (0..half)
                        .into_par_iter()
                        .map(|u| ef.add(v[2 * u], ef.mul(r_i, ef.sub(v[2 * u + 1], v[2 * u]))))
                        .collect();
                } else {
                    for u in 0..half {
                        let (f0, f1) = (v[2 * u], v[2 * u + 1]);
                        v[u] = ef.add(f0, ef.mul(r_i, ef.sub(f1, f0)));
                    }
                    v.truncate(half);
                }
            };
            fold_vec(&mut eq_tbl);
            fold_vec(&mut p_left);
            fold_vec(&mut p_right);
            fold_vec(&mut q_left);
            fold_vec(&mut q_right);
            cur_len = half;
        }

        let child_evals = [p_left[0], p_right[0], q_left[0], q_right[0]];
        for ce in &child_evals {
            tr.absorb_ext5(ce);
        }
        let r_child = tr.squeeze_ext5(ef, 2000 + k as u64);
        let mut z_next = Vec::with_capacity(k + 1);
        z_next.push(r_child);
        z_next.extend_from_slice(&r_vars);
        z_point = z_next;
        layers_out.push(GkrLayerExt5Proof {
            sumcheck_rounds,
            child_evals,
        });
    }

    let padded_len = 1usize << depth;
    let leaf_payload_eval = eval_mle_le_ext5(ef, payload_slice, padded_len, &z_point);
    tr.absorb_ext5(&leaf_payload_eval);

    (
        FractionTreeExt5Proof {
            depth,
            active_len: active,
            root,
            layer1_vals,
            layers: layers_out,
            leaf_payload_eval,
        },
        z_point,
    )
}

fn verify_single_tree_ext5(
    ef: &Ext5Field,
    tr: &mut PcsTranscript512,
    proof: &FractionTreeExt5Proof,
) -> Result<(Vec<Ext5>, Ext5, Ext5), String> {
    let p = ef.fp.p;
    let check_ext = |e: &Ext5| -> bool { e.iter().all(|&v| v < p) };
    if !check_ext(&proof.root[0]) || !check_ext(&proof.root[1]) {
        return Err("Ext5 root residue out of range".into());
    }
    if proof.root[1] == [0; 5] {
        return Err("LogUp-Ext5 root denominator Q_root == 0".into());
    }
    tr.absorb_ext5(&proof.root[0]);
    tr.absorb_ext5(&proof.root[1]);

    if proof.depth == 0 {
        return Err("FractionTreeExt5Proof depth == 0 unsupported".into());
    }
    if proof.layers.len() != proof.depth - 1 {
        return Err("FractionTreeExt5Proof layer count mismatch".into());
    }
    let [pl, pr, ql, qr] = proof.layer1_vals;
    if !check_ext(&pl) || !check_ext(&pr) || !check_ext(&ql) || !check_ext(&qr) {
        return Err("Ext5 layer1_vals residue out of range".into());
    }
    let want_p = ef.add(ef.mul(pl, qr), ef.mul(pr, ql));
    let want_q = ef.mul(ql, qr);
    if want_p != proof.root[0] || want_q != proof.root[1] {
        return Err("Ext5 GKR root 0->1 fraction check failed".into());
    }
    for v in &proof.layer1_vals {
        tr.absorb_ext5(v);
    }
    let z0 = tr.squeeze_ext5(ef, 1);
    let mut z_point = vec![z0];
    let mut cur_p = ef.add(pl, ef.mul(z0, ef.sub(pr, pl)));
    let mut cur_q = ef.add(ql, ef.mul(z0, ef.sub(qr, ql)));

    for (idx, layer) in proof.layers.iter().enumerate() {
        let k = idx + 1;
        if layer.sumcheck_rounds.len() != k {
            return Err(format!("Ext5 GKR layer {k} round count mismatch"));
        }
        let lam_p = tr.squeeze_ext5(ef, 100);
        let lam_q = tr.squeeze_ext5(ef, 200);
        let mut running_claim = ef.add(ef.mul(lam_p, cur_p), ef.mul(lam_q, cur_q));
        let mut r_vars = Vec::with_capacity(k);

        for (round, poly) in layer.sumcheck_rounds.iter().enumerate() {
            if poly.iter().any(|c| !check_ext(c)) {
                return Err("Ext5 sumcheck coeff out of range".into());
            }
            let g0 = poly[0];
            let g1 = ef.add(ef.add(poly[0], poly[1]), ef.add(poly[2], poly[3]));
            if ef.add(g0, g1) != running_claim {
                return Err(format!(
                    "Ext5 GKR sumcheck round {round} at layer {k} failed g(0)+g(1)==claim"
                ));
            }
            for ck in poly {
                tr.absorb_ext5(ck);
            }
            let r_i = tr.squeeze_ext5(ef, 1000 + round as u64);
            r_vars.push(r_i);
            let mut ev = poly[3];
            ev = ef.add(poly[2], ef.mul(r_i, ev));
            ev = ef.add(poly[1], ef.mul(r_i, ev));
            ev = ef.add(poly[0], ef.mul(r_i, ev));
            running_claim = ev;
        }

        let mut eq_zr = ef.one();
        let one = ef.one();
        for (&zb, &rb) in z_point.iter().zip(r_vars.iter()) {
            let t0 = ef.mul(ef.sub(one, zb), ef.sub(one, rb));
            let t1 = ef.mul(zb, rb);
            eq_zr = ef.mul(eq_zr, ef.add(t0, t1));
        }

        let [cpl, cpr, cql, cqr] = layer.child_evals;
        if !check_ext(&cpl) || !check_ext(&cpr) || !check_ext(&cql) || !check_ext(&cqr) {
            return Err("Ext5 child_evals out of range".into());
        }
        let p_term = ef.add(ef.mul(cpl, cqr), ef.mul(cpr, cql));
        let q_term = ef.mul(cql, cqr);
        let inner_sum = ef.add(ef.mul(lam_p, p_term), ef.mul(lam_q, q_term));
        for ce in &layer.child_evals {
            tr.absorb_ext5(ce);
        }
        if running_claim != ef.mul(eq_zr, inner_sum) {
            return Err(format!("Ext5 GKR layer {k} factored terminal check failed"));
        }

        let r_child = tr.squeeze_ext5(ef, 2000 + k as u64);
        cur_p = ef.add(cpl, ef.mul(r_child, ef.sub(cpr, cpl)));
        cur_q = ef.add(cql, ef.mul(r_child, ef.sub(cqr, cql)));
        let mut z_next = Vec::with_capacity(k + 1);
        z_next.push(r_child);
        z_next.extend_from_slice(&r_vars);
        z_point = z_next;
    }

    if !check_ext(&proof.leaf_payload_eval) {
        return Err("Ext5 leaf_payload_eval out of range".into());
    }
    tr.absorb_ext5(&proof.leaf_payload_eval);
    Ok((z_point, cur_p, cur_q))
}

#[inline]
fn squeeze_non_base_alpha_ext5(ef: &Ext5Field, tr: &mut PcsTranscript512) -> Ext5 {
    let mut alpha = tr.squeeze_ext5(ef, 0);
    if alpha[1] == 0 && alpha[2] == 0 && alpha[3] == 0 && alpha[4] == 0 {
        alpha[1] = 1;
    }
    alpha
}

pub fn prove_logup_gkr_ext5(
    ef: &Ext5Field,
    lookup_entries: &[u64],
    context_digest: &Digest400,
) -> Result<(LogUpExt5Proof, Vec<u64>), String> {
    let mults = count_multiplicities_parallel(lookup_entries)?;
    let prf = prove_logup_gkr_ext5_with_mults(ef, lookup_entries, &mults, context_digest);
    Ok((prf, mults))
}

pub fn prove_logup_gkr_ext5_with_mults(
    ef: &Ext5Field,
    lookup_entries: &[u64],
    mults: &[u64],
    context_digest: &Digest400,
) -> LogUpExt5Proof {
    assert_eq!(mults.len(), TABLE_SIZE);
    let mult_commitment = commit_multiplicities_400(mults);
    let mut tr = PcsTranscript512::new(
        "LOGUP_EXT5_RANGE20_V3",
        ef.fp.p,
        &mult_commitment,
        context_digest,
    );
    tr.absorb_u64s(&[lookup_entries.len() as u64]);
    let alpha = squeeze_non_base_alpha_ext5(ef, &mut tr);

    let active = lookup_entries.len();
    let padded_len = active.max(2).next_power_of_two();
    let depth = padded_len.trailing_zeros() as usize;
    let (wit_p, wit_q) =
        build_fraction_tree_upper_ext5(ef, alpha, lookup_entries, active, depth, false);
    let mut wit_tr = tr.fork_sub("WIT_TREE_EXT5", 0);
    let (wit_prf, _) = prove_single_tree_ext5(
        ef,
        alpha,
        &mut wit_tr,
        &wit_p,
        &wit_q,
        lookup_entries,
        active,
        depth,
        false,
    );
    drop(wit_p);
    drop(wit_q);

    let (tab_p, tab_q) =
        build_fraction_tree_upper_ext5(ef, alpha, mults, TABLE_SIZE, TABLE_LOG2, true);
    let mut tab_tr = tr.fork_sub("TAB_TREE_EXT5", 0);
    let (table_tree, _) = prove_single_tree_ext5(
        ef,
        alpha,
        &mut tab_tr,
        &tab_p,
        &tab_q,
        mults,
        TABLE_SIZE,
        TABLE_LOG2,
        true,
    );

    LogUpExt5Proof {
        total_lookups: lookup_entries.len(),
        mult_commitment,
        witness_trees: vec![wit_prf],
        table_tree,
    }
}

/// Verify a Quintic `Ext5` `D1b` LogUp-GKR proof (`>= 280`-bit RBR / `>= 140`-bit `[CDHZ25]` QROM),
/// returning `(wit_terminal_points, tab_terminal_point)` over `Ext5`!
pub fn verify_logup_gkr_ext5(
    ef: &Ext5Field,
    proof: &LogUpExt5Proof,
    context_digest: &Digest400,
    witness_and_mults: Option<(&[u64], &[u64])>,
) -> Result<(Vec<Vec<Ext5>>, Vec<Ext5>), String> {
    let _ = DIGEST400_LEN;
    if let Some((entries, mults)) = witness_and_mults {
        if entries.len() != proof.total_lookups {
            return Err("LogUpExt5 total_lookups mismatch".into());
        }
        if mults.len() != TABLE_SIZE {
            return Err("LogUpExt5 mults len != 2^20".into());
        }
        if commit_multiplicities_400(mults) != proof.mult_commitment {
            return Err("LogUpExt5 Digest400 multiplicity commitment mismatch".into());
        }
    }
    if proof.witness_trees.len() != 1 {
        return Err("LogUpExt5 expects monolithic single witness tree".into());
    }

    let mut tr = PcsTranscript512::new(
        "LOGUP_EXT5_RANGE20_V3",
        ef.fp.p,
        &proof.mult_commitment,
        context_digest,
    );
    tr.absorb_u64s(&[proof.total_lookups as u64]);
    let alpha = squeeze_non_base_alpha_ext5(ef, &mut tr);

    let w_prf = &proof.witness_trees[0];
    let want_depth = proof
        .total_lookups
        .max(2)
        .next_power_of_two()
        .trailing_zeros() as usize;
    if w_prf.active_len != proof.total_lookups || w_prf.depth != want_depth {
        return Err("LogUpExt5 witness tree active_len/depth mismatch".into());
    }
    let mut wit_tr = tr.fork_sub("WIT_TREE_EXT5", 0);
    let (z_w, p_claim, q_claim) = verify_single_tree_ext5(ef, &mut wit_tr, w_prf)?;
    let sel_ev = eval_prefix_selector_le_ext5(ef, w_prf.active_len, w_prf.depth, &z_w);
    if p_claim != sel_ev {
        return Err("LogUpExt5 witness leaf P != sel_MLE".into());
    }
    let one = ef.one();
    let want_q = ef.sub(
        ef.add(ef.mul(ef.sub(alpha, one), sel_ev), one),
        w_prf.leaf_payload_eval,
    );
    if q_claim != want_q {
        return Err("LogUpExt5 witness leaf Q != (alpha-1)*sel + 1 - f_MLE".into());
    }
    let wit_frac = ef.mul(w_prf.root[0], ef.inv(w_prf.root[1]));

    if let Some((entries, _)) = witness_and_mults {
        let actual_f = eval_mle_le_ext5(ef, entries, 1usize << w_prf.depth, &z_w);
        if actual_f != w_prf.leaf_payload_eval {
            return Err("LogUpExt5 witness MLE mismatch".into());
        }
    }

    if proof.table_tree.depth != TABLE_LOG2 || proof.table_tree.active_len != TABLE_SIZE {
        return Err("LogUpExt5 table tree depth/size != 2^20".into());
    }
    let mut tab_tr = tr.fork_sub("TAB_TREE_EXT5", 0);
    let (z_tab, tab_p, tab_q) = verify_single_tree_ext5(ef, &mut tab_tr, &proof.table_tree)?;
    let id_ev = eval_table_identity_le_ext5(ef, &z_tab);
    if tab_p != proof.table_tree.leaf_payload_eval {
        return Err("LogUpExt5 table leaf P != m(z_tab)".into());
    }
    if tab_q != ef.sub(alpha, id_ev) {
        return Err("LogUpExt5 table leaf Q != alpha - id(z_tab)".into());
    }
    let tab_frac = ef.mul(proof.table_tree.root[0], ef.inv(proof.table_tree.root[1]));
    if wit_frac != tab_frac {
        return Err(
            "LogUpExt5 rational multiset balance failed (out-of-range digit or forged multiplicity!)"
                .into(),
        );
    }

    if let Some((_, mults)) = witness_and_mults {
        let actual_m = eval_mle_le_ext5(ef, mults, TABLE_SIZE, &z_tab);
        if actual_m != proof.table_tree.leaf_payload_eval {
            return Err("LogUpExt5 table MLE mismatch".into());
        }
    }

    Ok((vec![z_w], z_tab))
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::HoistedParams;

    #[test]
    fn logup_gkr_accepts_valid_and_rejects_out_of_range() {
        let params = HoistedParams::n8192();
        let fp = &params.fp[0];
        let ctx = [0x42u8; 32];
        let mut entries: Vec<u64> = (0..50_000)
            .map(|i| ((i * 7919) % TABLE_SIZE) as u64)
            .collect();
        entries.push(0);
        entries.push((TABLE_SIZE - 1) as u64);

        for cfg in [
            LogUpConfig::BatchedC3 { chunk_log2: 15 },
            LogUpConfig::MonolithicC4,
            LogUpConfig::MonolithicC5,
        ] {
            let (prf, mults) = prove_logup_gkr(fp, &entries, cfg, &ctx).expect("honest prove");
            verify_logup_gkr(fp, &prf, &ctx, Some((&entries, &mults))).expect("honest full verify");
            verify_logup_gkr(fp, &prf, &ctx, None).expect("honest succinct GKR verify");

            // Falsifier: forge one out-of-range entry `entries[10] = 1 << 20` (outside [0, 2^20))
            // with ANY multiplicity vector (even adjusting sum(m) == M):
            let mut bad_entries = entries.clone();
            bad_entries[10] = TABLE_SIZE as u64; // 2^20 is OUT OF RANGE!
            let bad_prf = prove_logup_gkr_with_mults(fp, &bad_entries, &mults, cfg, &ctx);
            assert!(
                verify_logup_gkr(fp, &bad_prf, &ctx, Some((&bad_entries, &mults))).is_err(),
                "D1b LogUp-GKR must reject out-of-range digit 2^20!"
            );
            assert!(
                verify_logup_gkr(fp, &bad_prf, &ctx, None).is_err(),
                "succinct D1b LogUp-GKR must reject out-of-range digit 2^20 at root balance!"
            );
        }

        // Also test Quintic `Ext5` + `Digest400` LogUp-GKR (`>= 280`-bit RBR / `>= 140`-bit QROM):
        let ef5 = Ext5Field::new(*fp);
        let ctx400 = [0x5Au8; DIGEST400_LEN];
        let (prf5, mults5) = prove_logup_gkr_ext5(&ef5, &entries, &ctx400).expect("Ext5 prove");
        verify_logup_gkr_ext5(&ef5, &prf5, &ctx400, Some((&entries, &mults5)))
            .expect("Ext5 full verify");
        verify_logup_gkr_ext5(&ef5, &prf5, &ctx400, None).expect("Ext5 succinct verify");

        let mut bad_entries5 = entries;
        bad_entries5[10] = TABLE_SIZE as u64;
        let bad_prf5 = prove_logup_gkr_ext5_with_mults(&ef5, &bad_entries5, &mults5, &ctx400);
        assert!(verify_logup_gkr_ext5(&ef5, &bad_prf5, &ctx400, None).is_err());
    }
}
