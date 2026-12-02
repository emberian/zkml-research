#![deny(warnings)]
//! `Ext10` (`BabyBear[X]/(X^{10} - 11)`, `|Ext10| ≈ 2^{309.069}`) + 50-byte (`400`-bit) `cSHAKE256`
//! Johnson-Radius Progressive Shift-Batched WHIR, Lockstep 13-Tree `D1b` LogUp-GKR, Lockstep 64-Job
//! `GMaskExt10` `BlindedEinSum`, Joint Stage-0 4-Matrix Online Commitment, and Integer-Millibit
//! `[CDHZ25]` / `[DKT26]` Composed RBR & QROM Soundness Calculator for `Full24LayerQwen35Receipt`.

use crate::ext10::{
    build_eq_suffix_tables_ext10, build_eq_table_lsb_ext10, build_merkle_tree50, cshake256_50,
    dot_ext10_bb, eq_lin_ext10, eq_mle_ext10, eval_cubic_zero_one_two_inf_ext10, eval_poly_ext10,
    eval_poly_ext10_at_bb, fold_ext10, mle_eval_bb_at_ext10, pack_ext10_slice, read_digest50,
    reduce_u128_bb, unpack_ext10_slice, Digest400, Ext10, Ext10Transcript, MerkleMultiProof50,
};
use crate::ext4::{
    badd, binv, bmul, bpow, bsub, os_random_seed_32, root_of_unity_bb, ByteCursor, CShakeRng,
    G_PRIM, INV2_BB, P, P_U32,
};
use crate::whir_ext4::{pack_bb_31b, unpack_bb_31b, SubtableMeta};
use rayon::prelude::*;
use std::collections::BTreeMap;
use std::ops::{Add, Mul, Neg, Sub};

pub const ONLINE_S0_LEAF_DOM_50: &[u8] = b"QW35-24L-ONL-S0-LEAF50-V2";
pub const ONLINE_S0_NODE_DOM_50: &[u8] = b"QW35-24L-ONL-S0-NODE50-V2";
pub const ONLINE_FOLD_LEAF_DOM_50: &[u8] = b"QW35-24L-ONL-FOLD-LEAF50-V2";
pub const ONLINE_FOLD_NODE_DOM_50: &[u8] = b"QW35-24L-ONL-FOLD-NODE50-V2";

pub const PUB_W_S0_LEAF_DOM_50: &[u8] = b"QW35-24L-PUBW-S0-LEAF50-V2";
pub const PUB_W_S0_NODE_DOM_50: &[u8] = b"QW35-24L-PUBW-S0-NODE50-V2";
pub const PUB_W_FOLD_LEAF_DOM_50: &[u8] = b"QW35-24L-PUBW-FOLD-LEAF50-V2";
pub const PUB_W_FOLD_NODE_DOM_50: &[u8] = b"QW35-24L-PUBW-FOLD-NODE50-V2";

/// Canonical progressive WHIR schedule for `PublicWeightOpeningProof24L` (`w_0 = 22 -> w_final = 7`):
/// `(blowup, step_vars, num_queries)`.
pub const PUBLIC_WEIGHT_WHIR_STAGES: [(usize, usize, usize); 4] =
    [(4, 3, 276), (64, 4, 94), (256, 4, 70), (256, 4, 70)];

/// Canonical progressive WHIR schedule for `OnlineWhirBatchOpeningProofExt10` (`w_0 = 20 -> w_final = 7`):
/// `(blowup, step_vars, num_queries)`.
pub const ONLINE_WHIR_STAGES: [(usize, usize, usize); 4] =
    [(8, 4, 190), (64, 3, 94), (256, 3, 70), (256, 3, 70)];

// ================================================================================================
// §1. Cache-Friendly Stage-Packed BabyBear NTT & `CosetLevelExt10` (`log_n <= 26`)
// ================================================================================================

pub struct PackedNttPlanBb {
    pub n: usize,
    lg: u32,
    stage_tw: Vec<u32>,
}

impl PackedNttPlanBb {
    pub fn new(n: usize) -> Self {
        assert!(n.is_power_of_two() && n >= 2);
        let lg = n.trailing_zeros();
        let mut stage_tw = Vec::with_capacity(n - 1);
        let mut len = 2usize;
        while len <= n {
            let omega = root_of_unity_bb(len);
            let mut cur = 1u32;
            for _ in 0..(len / 2) {
                stage_tw.push(cur);
                cur = bmul(cur, omega);
            }
            len <<= 1;
        }
        Self { n, lg, stage_tw }
    }

    pub fn forward_in_place(&self, a: &mut [u32]) {
        assert_eq!(a.len(), self.n);
        let shift = usize::BITS - self.lg;
        for i in 0..self.n {
            let r = i.reverse_bits() >> shift;
            if i < r {
                a.swap(i, r);
            }
        }
        let mut tw_off = 0usize;
        let mut len = 2usize;
        while len <= self.n {
            let half = len / 2;
            let tw = &self.stage_tw[tw_off..tw_off + half];
            for chunk in a.chunks_exact_mut(len) {
                let (lo, hi) = chunk.split_at_mut(half);
                for j in 0..half {
                    let u = lo[j];
                    let v = bmul(hi[j], tw[j]);
                    lo[j] = badd(u, v);
                    hi[j] = bsub(u, v);
                }
            }
            tw_off += half;
            len <<= 1;
        }
    }
}

/// Canonical BabyBear coset shift `\zeta_\nu = G_{PRIM}^{2^{26 - \nu}} mod P` for `log_n <= 26`
/// (`two_adicity = 27`, disjoint from `{0}` and aligned under squaring).
#[inline]
pub fn canonical_coset_shift_bb_26(log_n_pts: usize) -> u32 {
    assert!(log_n_pts <= 26);
    bpow(G_PRIM, 1u64 << (26 - log_n_pts))
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct CosetLevelExt10 {
    pub log_n: usize,
    pub n_pts: usize,
    pub shift: u32,
    pub omega: u32,
}

impl CosetLevelExt10 {
    pub fn new(log_n: usize) -> Self {
        let n_pts = 1usize << log_n;
        Self {
            log_n,
            n_pts,
            shift: canonical_coset_shift_bb_26(log_n),
            omega: root_of_unity_bb(n_pts),
        }
    }

    pub fn fold(&self, kr: usize) -> Self {
        assert!(kr <= self.log_n);
        let b = 1u64 << kr;
        Self {
            log_n: self.log_n - kr,
            n_pts: self.n_pts >> kr,
            shift: bpow(self.shift, b),
            omega: bpow(self.omega, b),
        }
    }

    #[inline]
    pub fn point(&self, j: usize) -> u32 {
        bmul(self.shift, bpow(self.omega, j as u64))
    }

    #[inline]
    pub fn fiber_base_and_zeta(&self, kr: usize, f_idx: usize) -> (u32, u32) {
        let log_next = self.log_n - kr;
        let x0 = bmul(self.shift, bpow(self.omega, f_idx as u64));
        let zeta = bpow(self.omega, 1u64 << log_next);
        (x0, zeta)
    }

    #[inline]
    pub fn fiber_point_indices(&self, kr: usize, f_idx: usize) -> Vec<usize> {
        let stride = 1usize << (self.log_n - kr);
        let b = 1usize << kr;
        (0..b).map(|m| f_idx + m * stride).collect()
    }
}

pub fn encode_ext10_on_coset_fast(lvl: &CosetLevelExt10, poly: &[Ext10]) -> Vec<Ext10> {
    let w = poly.len();
    let plan = PackedNttPlanBb::new(lvl.n_pts);
    let mut sp = Vec::with_capacity(w);
    let mut cur = 1u32;
    for _ in 0..w {
        sp.push(cur);
        cur = bmul(cur, lvl.shift);
    }
    let limbs: Vec<Vec<u32>> = (0..10usize)
        .into_par_iter()
        .map(|l| {
            let mut buf = vec![0u32; lvl.n_pts];
            for k in 0..w {
                buf[k] = bmul(poly[k].0[l], sp[k]);
            }
            plan.forward_in_place(&mut buf);
            buf
        })
        .collect();
    (0..lvl.n_pts)
        .into_par_iter()
        .map(|j| Ext10(std::array::from_fn(|l| limbs[l][j])))
        .collect()
}

pub fn batch_invert_bb(xs: &[u32]) -> Vec<u32> {
    if xs.is_empty() {
        return Vec::new();
    }
    let mut prefs = Vec::with_capacity(xs.len());
    let mut acc = 1u32;
    for &x in xs {
        debug_assert_ne!(x, 0);
        prefs.push(acc);
        acc = bmul(acc, x);
    }
    let mut inv_acc = binv(acc).expect("non-zero coset points");
    let mut out = vec![0u32; xs.len()];
    for i in (0..xs.len()).rev() {
        out[i] = bmul(inv_acc, prefs[i]);
        inv_acc = bmul(inv_acc, xs[i]);
    }
    out
}

#[inline]
pub fn fold_fiber_ext10(
    fv: &[Ext10],
    kr: usize,
    x0_inv: u32,
    z_inv_pows: &[u32],
    b_inv: u32,
    eq_alpha: &[Ext10],
) -> Ext10 {
    let b_len = 1usize << kr;
    debug_assert_eq!(fv.len(), b_len);
    let mut buf = fv.to_vec();
    if kr > 0 {
        let shift = usize::BITS - (kr as u32);
        for i in 0..b_len {
            let rev = i.reverse_bits() >> shift;
            if i < rev {
                buf.swap(i, rev);
            }
        }
        let mut len = 2usize;
        while len <= b_len {
            let half = len / 2;
            let step = b_len / len;
            for st in (0..b_len).step_by(len) {
                for j in 0..half {
                    let u = buf[st + j];
                    let v = buf[st + j + half].scale_bb(z_inv_pows[j * step]);
                    buf[st + j] = u.add(v);
                    buf[st + j + half] = u.sub(v);
                }
            }
            len <<= 1;
        }
    }
    let mut acc = Ext10::ZERO;
    let mut sc = b_inv;
    for b in 0..b_len {
        acc = acc.add(eq_alpha[b].mul(buf[b].scale_bb(sc)));
        sc = bmul(sc, x0_inv);
    }
    acc
}

pub fn build_monomial_tensor_ext10(z: Ext10, log_w: usize) -> Vec<Ext10> {
    let mut v = Vec::with_capacity(1usize << log_w);
    v.push(Ext10::ONE);
    let mut z_pow = z;
    for _ in 0..log_w {
        let cur_len = v.len();
        for i in 0..cur_len {
            let prod = v[i].mul(z_pow);
            v.push(prod);
        }
        z_pow = z_pow.sq();
    }
    v
}

/// Fast Kronecker (`2^{lg/2} × 2^{lg - lg/2}`) addition of `\sum_{j=0}^{t-1} tau_shift^{j+1} · y_j^u`
/// (`y_j in F_p`) into `w_acc[0..2^{lg}]`.
pub fn add_shift_monomials_to_w_acc(w_acc: &mut [Ext10], y_pts_bb: &[u32], tau_shift: Ext10) {
    let w = w_acc.len();
    assert!(w.is_power_of_two());
    let lg = w.trailing_zeros() as usize;
    let t = y_pts_bb.len();
    if t == 0 {
        return;
    }
    let lg_lo = lg / 2;
    let lg_hi = lg - lg_lo;
    let lo_len = 1usize << lg_lo;
    let hi_len = 1usize << lg_hi;

    let mut lo_tbl = vec![0u32; t * lo_len];
    let mut y_step = vec![0u32; t];
    for (j, &y) in y_pts_bb.iter().enumerate() {
        let mut cur = 1u32;
        for u_lo in 0..lo_len {
            lo_tbl[j * lo_len + u_lo] = cur;
            cur = bmul(cur, y);
        }
        y_step[j] = cur; // `y^{lo_len}`
    }

    let mut tau_pows = Vec::with_capacity(t);
    let mut tp = tau_shift;
    for _ in 0..t {
        tau_pows.push(tp);
        tp = tp.mul(tau_shift);
    }

    let mut hi_tbl = vec![Ext10::ZERO; hi_len * t];
    for j in 0..t {
        let mut cur = tau_pows[j];
        let step_j = y_step[j];
        for u_hi in 0..hi_len {
            hi_tbl[u_hi * t + j] = cur;
            cur = cur.scale_bb(step_j);
        }
    }

    let p = P as u128;
    w_acc
        .par_chunks_exact_mut(lo_len)
        .enumerate()
        .for_each(|(u_hi, dst_lo)| {
            let hi_row = &hi_tbl[u_hi * t..(u_hi + 1) * t];
            for (u_lo, slot) in dst_lo.iter_mut().enumerate() {
                let mut acc = [0u128; 10];
                for j in 0..t {
                    let lv = lo_tbl[j * lo_len + u_lo] as u128;
                    let hv = hi_row[j].0;
                    for l in 0..10 {
                        acc[l] += lv * (hv[l] as u128);
                    }
                    if (j & 31) == 31 {
                        for l in &mut acc {
                            *l %= p;
                        }
                    }
                }
                let delta = Ext10(std::array::from_fn(|l| (acc[l] % p) as u32));
                *slot = slot.add(delta);
            }
        });
}

// ================================================================================================
// §2. `GMaskExt10` & Lockstep 64-Job `BlindedEinSumExt10Proof` (`TVD == 0`, `22` Interactive Rounds)
// ================================================================================================

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct GMaskSpecExt10 {
    pub name: String,
    pub num_rounds: usize,
    pub deg: usize,
}

impl GMaskSpecExt10 {
    pub fn new(name: impl Into<String>, num_rounds: usize, deg: usize) -> Self {
        assert!(num_rounds >= 1 && deg >= 1);
        Self {
            name: name.into(),
            num_rounds,
            deg,
        }
    }
}

#[derive(Clone, Debug)]
pub struct GMaskExt10 {
    pub specs: Vec<GMaskSpecExt10>,
    offsets: BTreeMap<String, (usize, usize, usize)>,
    pub coeffs: Vec<Ext10>,
}

impl GMaskExt10 {
    pub fn sample(specs: Vec<GMaskSpecExt10>, rng: &mut CShakeRng) -> Self {
        let mut offsets = BTreeMap::new();
        let mut total_ext = 0usize;
        for sp in &specs {
            assert!(!offsets.contains_key(&sp.name));
            offsets.insert(sp.name.clone(), (total_ext, sp.num_rounds, sp.deg));
            total_ext += sp.num_rounds * (sp.deg + 1);
        }
        let coeffs: Vec<Ext10> = (0..total_ext)
            .map(|_| Ext10(std::array::from_fn(|_| rng.next_bb())))
            .collect();
        Self {
            specs,
            offsets,
            coeffs,
        }
    }

    #[inline]
    pub fn padded_limb_len(&self) -> usize {
        self.coeffs.len().max(4).next_power_of_two()
    }

    /// Export the 10 BabyBear coordinate limbs as 10 power-of-two tables.
    pub fn to_ten_bb_tables(&self) -> [Vec<u32>; 10] {
        let cap = self.padded_limb_len();
        let mut out: [Vec<u32>; 10] = std::array::from_fn(|_| vec![0u32; cap]);
        for (i, c) in self.coeffs.iter().enumerate() {
            for (slot_tbl, &cl) in out.iter_mut().zip(c.0.iter()) {
                slot_tbl[i] = cl;
            }
        }
        out
    }

    #[inline]
    fn poly_slice(&self, name: &str, j: usize) -> &[Ext10] {
        let &(off, l, deg) = self.offsets.get(name).expect("unknown GMaskExt10 spec");
        assert!(j < l);
        let st = off + j * (deg + 1);
        &self.coeffs[st..st + deg + 1]
    }

    pub fn hypercube_sum(&self, name: &str) -> Ext10 {
        let &(_, l, _) = self.offsets.get(name).expect("unknown GMaskExt10 spec");
        let scale = bpow(2, (l - 1) as u64);
        let mut acc = Ext10::ZERO;
        for j in 0..l {
            let c = self.poly_slice(name, j);
            let mut gj1 = Ext10::ZERO;
            for &ck in c {
                gj1 = gj1.add(ck);
            }
            acc = acc.add(c[0]).add(gj1);
        }
        acc.scale_bb(scale)
    }

    pub fn round_poly(&self, name: &str, i: usize, r_prefix: &[Ext10]) -> Vec<Ext10> {
        let &(_, l, deg) = self.offsets.get(name).expect("unknown GMaskExt10 spec");
        assert!(i < l && r_prefix.len() == i);
        let a_scale = bpow(2, (l - 1 - i) as u64);
        let mut pref = Ext10::ZERO;
        for (j, &rj) in r_prefix.iter().enumerate() {
            pref = pref.add(eval_poly_ext10(self.poly_slice(name, j), rj));
        }
        let ci = self.poly_slice(name, i);
        let mut k0 = pref.add(ci[0]).scale_bb(a_scale);
        if i + 1 < l {
            let b_scale = bpow(2, (l - 2 - i) as u64);
            let mut rem = Ext10::ZERO;
            for j in (i + 1)..l {
                let cj = self.poly_slice(name, j);
                let mut gj1 = Ext10::ZERO;
                for &ck in cj {
                    gj1 = gj1.add(ck);
                }
                rem = rem.add(cj[0]).add(gj1);
            }
            k0 = k0.add(rem.scale_bb(b_scale));
        }
        let mut out = Vec::with_capacity(deg + 1);
        out.push(k0);
        for &ck in &ci[1..] {
            out.push(ck.scale_bb(a_scale));
        }
        out
    }

    pub fn blind_round_poly(
        &self,
        name: &str,
        i: usize,
        r_prefix: &[Ext10],
        rho: Ext10,
        unmasked: &[Ext10],
    ) -> Vec<Ext10> {
        let gp = self.round_poly(name, i, r_prefix);
        assert_eq!(unmasked.len(), gp.len());
        unmasked
            .iter()
            .zip(gp.iter())
            .map(|(&s, &g)| s.add(rho.mul(g)))
            .collect()
    }

    pub fn build_spec_weights(
        specs: &[GMaskSpecExt10],
        spec_name: &str,
        r_challenges: &[Ext10],
    ) -> (SparseGMaskSlice, SparseGMaskSlice) {
        let mut total = 0usize;
        let mut target = None;
        for sp in specs {
            if sp.name == spec_name {
                target = Some((total, sp.num_rounds, sp.deg));
            }
            total += sp.num_rounds * (sp.deg + 1);
        }
        let (off, l, deg) = target.expect("spec_name missing");
        assert_eq!(r_challenges.len(), l);
        let cap = total.max(4).next_power_of_two();
        let scale_g = bpow(2, (l - 1) as u64);
        let two_g = bmul(2, scale_g);
        let slice_len = l * (deg + 1);
        let mut w_sum = Vec::with_capacity(slice_len);
        let mut w_at = Vec::with_capacity(slice_len);
        for &rj in r_challenges {
            w_sum.push(Ext10::from_bb(two_g));
            for _ in 1..=deg {
                w_sum.push(Ext10::from_bb(scale_g));
            }
            let mut r_pw = Ext10::ONE;
            for _ in 0..=deg {
                w_at.push(r_pw);
                r_pw = r_pw.mul(rj);
            }
        }
        (
            SparseGMaskSlice {
                cap,
                offset: off,
                weights: w_sum,
            },
            SparseGMaskSlice {
                cap,
                offset: off,
                weights: w_at,
            },
        )
    }
}

#[derive(Clone, Debug)]
pub struct SparseGMaskSlice {
    pub cap: usize,
    pub offset: usize,
    pub weights: Vec<Ext10>,
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct BlindedEinSumExt10Proof {
    pub gmask_sum: Ext10,
    pub rounds: Vec<[Ext10; 4]>,
}

impl BlindedEinSumExt10Proof {
    pub fn write_to(&self, out: &mut Vec<u8>) {
        out.push(self.rounds.len() as u8);
        let mut xs = Vec::with_capacity(1 + self.rounds.len() * 4);
        xs.push(self.gmask_sum);
        for r in &self.rounds {
            xs.extend_from_slice(r);
        }
        pack_ext10_slice(&xs, out);
    }

    pub fn read_from(cur: &mut ByteCursor<'_>) -> Result<Self, String> {
        let n_r = cur.read_u8()? as usize;
        if n_r == 0 || n_r > 30 {
            return Err("invalid BlindedEinSumExt10Proof round count".into());
        }
        let xs = unpack_ext10_slice(cur, 1 + n_r * 4)?;
        if xs.len() != 1 + n_r * 4 {
            return Err("BlindedEinSumExt10Proof Ext10 count mismatch".into());
        }
        let gmask_sum = xs[0];
        let mut rounds = Vec::with_capacity(n_r);
        for i in 0..n_r {
            let st = 1 + 4 * i;
            rounds.push([xs[st], xs[st + 1], xs[st + 2], xs[st + 3]]);
        }
        Ok(Self { gmask_sum, rounds })
    }
}

#[inline]
fn cubic_monomial_from_012inf_ext10(p0: Ext10, p1: Ext10, p2: Ext10, p_inf: Ext10) -> [Ext10; 4] {
    let six_c3 = p_inf.scale_bb(6);
    let two_p1 = p1.add(p1);
    let c2 = p2.sub(two_p1).add(p0).sub(six_c3).scale_bb(INV2_BB);
    let c1 = p1.sub(p0).sub(c2).sub(p_inf);
    [p0, c1, c2, p_inf]
}

pub struct EinSumProverInput {
    pub left_tab: Vec<Ext10>,
    pub right_tab: Vec<Ext10>,
    pub mu_s: usize,
    pub kappa: usize,
    pub z_s: Vec<Ext10>,
    pub spec_name: String,
}

pub struct SolvedEinSumExt10 {
    pub prf: BlindedEinSumExt10Proof,
    pub rho: Ext10,
    pub challenges: Vec<Ext10>,
    pub left_at_r: Ext10,
    pub right_at_r: Ext10,
    pub term: Ext10,
}

/// Prove a batch of `BlindedEinSumExt10` instances in **lockstep** (`1 + max_m` interactive rounds!).
pub fn prove_lockstep_einsum_batch_ext10(
    inputs: Vec<EinSumProverInput>,
    init_point_evals: &[Ext10],
    gmask: &GMaskExt10,
    tr: &mut Ext10Transcript,
) -> Vec<SolvedEinSumExt10> {
    let n_jobs = inputs.len();
    assert!(n_jobs > 0);
    tr.absorb_ext10_slice(b"init_evs", init_point_evals);

    let gmask_sums: Vec<Ext10> = inputs
        .iter()
        .map(|inp| gmask.hypercube_sum(&inp.spec_name))
        .collect();
    tr.absorb_ext10_slice(b"gm_es_gsums", &gmask_sums);
    let rhos = tr.squeeze_ext10_vec(b"gm_es_rhos", n_jobs, true);

    struct ActiveState {
        l_cur: Vec<Ext10>,
        r_cur: Vec<Ext10>,
        mu_s: usize,
        kappa: usize,
        m: usize,
        z_s: Vec<Ext10>,
        suf_tables: Vec<Vec<Ext10>>,
        spec_name: String,
        rho: Ext10,
        prefix_eq: Ext10,
        rounds: Vec<[Ext10; 4]>,
        challenges: Vec<Ext10>,
    }

    let max_m = inputs.iter().map(|i| i.mu_s + i.kappa).max().unwrap();
    let mut states: Vec<ActiveState> = inputs
        .into_par_iter()
        .zip(rhos.par_iter())
        .map(|(inp, &rho)| {
            let m = inp.mu_s + inp.kappa;
            assert_eq!(inp.left_tab.len(), 1usize << m);
            assert_eq!(inp.right_tab.len(), 1usize << m);
            assert_eq!(inp.z_s.len(), inp.mu_s);
            let suf_tables = build_eq_suffix_tables_ext10(&inp.z_s);
            ActiveState {
                l_cur: inp.left_tab,
                r_cur: inp.right_tab,
                mu_s: inp.mu_s,
                kappa: inp.kappa,
                m,
                z_s: inp.z_s,
                suf_tables,
                spec_name: inp.spec_name,
                rho,
                prefix_eq: Ext10::ONE,
                rounds: Vec::with_capacity(m),
                challenges: Vec::with_capacity(m),
            }
        })
        .collect();

    for round_idx in 0..max_m {
        let polys: Vec<Option<[Ext10; 4]>> = states
            .par_iter()
            .map(|st| {
                if round_idx >= st.m {
                    return None;
                }
                let unmasked = if round_idx < st.mu_s {
                    let u = round_idx;
                    let suf = &st.suf_tables[st.mu_s - 1 - u];
                    let rem_h_pairs = suf.len();
                    let nk = 1usize << st.kappa;
                    let stride_p = rem_h_pairs * 2;
                    let mut q0 = Ext10::ZERO;
                    let mut q1 = Ext10::ZERO;
                    let mut q2 = Ext10::ZERO;
                    let mut q_inf = Ext10::ZERO;
                    for (h_rem, &w) in suf.iter().enumerate() {
                        let mut s0 = Ext10::ZERO;
                        let mut s1 = Ext10::ZERO;
                        let mut s2 = Ext10::ZERO;
                        let mut sinf = Ext10::ZERO;
                        for q in 0..nk {
                            let idx0 = q * stride_p + 2 * h_rem;
                            let (a0, a1) = (st.l_cur[idx0], st.l_cur[idx0 + 1]);
                            let (b0, b1) = (st.r_cur[idx0], st.r_cur[idx0 + 1]);
                            let da = a1.sub(a0);
                            let db = b1.sub(b0);
                            let a2 = a1.add(da);
                            let b2 = b1.add(db);
                            s0 = s0.add(a0.mul(b0));
                            s1 = s1.add(a1.mul(b1));
                            s2 = s2.add(a2.mul(b2));
                            sinf = sinf.add(da.mul(db));
                        }
                        q0 = q0.add(w.mul(s0));
                        q1 = q1.add(w.mul(s1));
                        q2 = q2.add(w.mul(s2));
                        q_inf = q_inf.add(w.mul(sinf));
                    }
                    let zu = st.z_s[u];
                    let eq0 = st.prefix_eq.mul(Ext10::ONE.sub(zu));
                    let eq1 = st.prefix_eq.mul(zu);
                    let eq2 = st.prefix_eq.mul(zu.scale_bb(3).sub(Ext10::ONE));
                    let eq_slope = st.prefix_eq.mul(zu.add(zu).sub(Ext10::ONE));
                    cubic_monomial_from_012inf_ext10(
                        eq0.mul(q0),
                        eq1.mul(q1),
                        eq2.mul(q2),
                        eq_slope.mul(q_inf),
                    )
                } else {
                    let half = st.l_cur.len() / 2;
                    let mut c0 = Ext10::ZERO;
                    let mut c1 = Ext10::ZERO;
                    let mut c2 = Ext10::ZERO;
                    for idx in 0..half {
                        let (a0, a1) = (st.l_cur[2 * idx], st.l_cur[2 * idx + 1]);
                        let (b0, b1) = (st.r_cur[2 * idx], st.r_cur[2 * idx + 1]);
                        let da = a1.sub(a0);
                        let db = b1.sub(b0);
                        c0 = c0.add(a0.mul(b0));
                        c1 = c1.add(a0.mul(db).add(da.mul(b0)));
                        c2 = c2.add(da.mul(db));
                    }
                    [
                        st.prefix_eq.mul(c0),
                        st.prefix_eq.mul(c1),
                        st.prefix_eq.mul(c2),
                        Ext10::ZERO,
                    ]
                };
                let bv = gmask.blind_round_poly(
                    &st.spec_name,
                    round_idx,
                    &st.challenges,
                    st.rho,
                    &unmasked,
                );
                Some([bv[0], bv[1], bv[2], bv[3]])
            })
            .collect();

        let mut flat_absorb = Vec::with_capacity(n_jobs * 4);
        let mut active_indices = Vec::with_capacity(n_jobs);
        for (j_idx, opt_p) in polys.iter().enumerate() {
            if let Some(p) = opt_p {
                flat_absorb.extend_from_slice(p);
                active_indices.push(j_idx);
            }
        }
        tr.absorb_ext10_slice(b"gm_es_rd_batch", &flat_absorb);
        let chs = tr.squeeze_ext10_vec(b"gm_es_ch_batch", active_indices.len(), true);

        let mut ch_per_job = vec![None; n_jobs];
        for (&j_idx, &ch) in active_indices.iter().zip(chs.iter()) {
            ch_per_job[j_idx] = Some(ch);
        }

        states.par_iter_mut().enumerate().for_each(|(j_idx, st)| {
            if let Some(ch) = ch_per_job[j_idx] {
                let poly = polys[j_idx].unwrap();
                st.rounds.push(poly);
                st.challenges.push(ch);
                st.l_cur = fold_ext10(&st.l_cur, ch);
                st.r_cur = fold_ext10(&st.r_cur, ch);
                if round_idx < st.mu_s {
                    st.prefix_eq = st.prefix_eq.mul(eq_lin_ext10(st.z_s[round_idx], ch));
                }
            }
        });
    }

    states
        .into_iter()
        .zip(gmask_sums)
        .map(|(st, gmask_sum)| {
            let term = eval_poly_ext10(st.rounds.last().unwrap(), *st.challenges.last().unwrap());
            SolvedEinSumExt10 {
                prf: BlindedEinSumExt10Proof {
                    gmask_sum,
                    rounds: st.rounds,
                },
                rho: st.rho,
                challenges: st.challenges,
                left_at_r: st.l_cur[0],
                right_at_r: st.r_cur[0],
                term,
            }
        })
        .collect()
}

/// Replay the lockstep `BlindedEinSumExt10Proof` transcript on the verifier (`1 + max_m` interactive rounds),
/// returning `(rho_j, challenges_j)` for every proof `j`.
pub fn replay_lockstep_einsum_transcript_ext10(
    init_point_evals: &[Ext10],
    prfs: &[&BlindedEinSumExt10Proof],
    tr: &mut Ext10Transcript,
) -> Vec<(Ext10, Vec<Ext10>)> {
    let n_jobs = prfs.len();
    tr.absorb_ext10_slice(b"init_evs", init_point_evals);
    let gsums: Vec<Ext10> = prfs.iter().map(|p| p.gmask_sum).collect();
    tr.absorb_ext10_slice(b"gm_es_gsums", &gsums);
    let rhos = tr.squeeze_ext10_vec(b"gm_es_rhos", n_jobs, true);

    let max_m = prfs.iter().map(|p| p.rounds.len()).max().unwrap_or(0);
    let mut all_chs: Vec<Vec<Ext10>> = prfs
        .iter()
        .map(|p| Vec::with_capacity(p.rounds.len()))
        .collect();

    for round_idx in 0..max_m {
        let mut flat_absorb = Vec::with_capacity(n_jobs * 4);
        let mut active_indices = Vec::with_capacity(n_jobs);
        for (j_idx, p) in prfs.iter().enumerate() {
            if round_idx < p.rounds.len() {
                flat_absorb.extend_from_slice(&p.rounds[round_idx]);
                active_indices.push(j_idx);
            }
        }
        tr.absorb_ext10_slice(b"gm_es_rd_batch", &flat_absorb);
        let chs = tr.squeeze_ext10_vec(b"gm_es_ch_batch", active_indices.len(), true);
        for (&j_idx, &ch) in active_indices.iter().zip(chs.iter()) {
            all_chs[j_idx].push(ch);
        }
    }

    rhos.into_iter().zip(all_chs).collect()
}

/// Verify an individual `BlindedEinSumExt10Proof`'s round polynomials against `(unmasked_claim, rho, challenges)`.
pub fn verify_precomputed_einsum_ext10(
    unmasked_claim: Ext10,
    mu_s: usize,
    kappa: usize,
    z_s: &[Ext10],
    prf: &BlindedEinSumExt10Proof,
    rho: Ext10,
    challenges: &[Ext10],
) -> Result<Ext10, String> {
    let m = mu_s + kappa;
    if z_s.len() != mu_s || prf.rounds.len() != m || challenges.len() != m {
        return Err("BlindedEinSumExt10Proof dimension mismatch".into());
    }
    let mut running = unmasked_claim.add(rho.mul(prf.gmask_sum));
    for (i, (poly, &ch)) in prf.rounds.iter().zip(challenges.iter()).enumerate() {
        let p0 = poly[0];
        let p1 = poly[0].add(poly[1]).add(poly[2]).add(poly[3]);
        if p0.add(p1) != running {
            return Err(format!(
                "BlindedEinSumExt10Proof round {i} failed p(0)+p(1) == claim"
            ));
        }
        running = eval_poly_ext10(poly, ch);
    }
    Ok(running)
}

// ================================================================================================
// §3. Lockstep 13-Tree `D1b` LogUp-GKR over `Ext10` (`CubicZeroTwoInfExt10Msg`, `310`b Bit-Packed)
// ================================================================================================

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct D1bLayerExt10Proof {
    /// Length `step`, each `[p(0), p(2), p(∞)]` (`p(1) = sigma - p(0)` reconstructed by verifier!).
    pub rounds: Vec<[Ext10; 3]>,
    pub p_lo: Ext10,
    pub p_hi: Ext10,
    pub q_lo: Ext10,
    pub q_hi: Ext10,
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct D1bRangeExt10Proof {
    pub m_wit: usize,
    pub m_tab: usize,
    pub root_q: Ext10,
    pub layers: Vec<D1bLayerExt10Proof>,
    pub rem_leaf_eval: Ext10,
    pub mult_leaf_eval: Ext10,
}

impl D1bRangeExt10Proof {
    pub fn write_to(&self, out: &mut Vec<u8>) {
        out.push(self.m_wit as u8);
        out.push(self.m_tab as u8);
        let n_rounds_total: usize = self.layers.iter().map(|l| l.rounds.len()).sum();
        let mut scalars = Vec::with_capacity(3 + self.layers.len() * 4 + n_rounds_total * 3);
        scalars.push(self.root_q);
        scalars.push(self.rem_leaf_eval);
        scalars.push(self.mult_leaf_eval);
        for lyr in &self.layers {
            scalars.push(lyr.p_lo);
            scalars.push(lyr.p_hi);
            scalars.push(lyr.q_lo);
            scalars.push(lyr.q_hi);
            for r in &lyr.rounds {
                scalars.extend_from_slice(r);
            }
        }
        pack_ext10_slice(&scalars, out);
    }

    pub fn read_from(cur: &mut ByteCursor<'_>) -> Result<Self, String> {
        let m_wit = cur.read_u8()? as usize;
        let m_tab = cur.read_u8()? as usize;
        if m_wit == 0 || m_wit > 26 || m_tab == 0 || m_tab > m_wit {
            return Err("invalid D1bRangeExt10Proof dimensions".into());
        }
        let n_layers = m_wit + 1;
        let n_rounds_total = m_wit * (m_wit + 1) / 2;
        let expected_len = 3 + n_layers * 4 + n_rounds_total * 3;
        let scalars = unpack_ext10_slice(cur, expected_len)?;
        if scalars.len() != expected_len {
            return Err("D1bRangeExt10Proof scalar count mismatch".into());
        }
        let root_q = scalars[0];
        let rem_leaf_eval = scalars[1];
        let mult_leaf_eval = scalars[2];
        let mut pos = 3usize;
        let mut layers = Vec::with_capacity(n_layers);
        for step in 0..=m_wit {
            let p_lo = scalars[pos];
            let p_hi = scalars[pos + 1];
            let q_lo = scalars[pos + 2];
            let q_hi = scalars[pos + 3];
            pos += 4;
            let mut rounds = Vec::with_capacity(step);
            for _ in 0..step {
                rounds.push([scalars[pos], scalars[pos + 1], scalars[pos + 2]]);
                pos += 3;
            }
            layers.push(D1bLayerExt10Proof {
                rounds,
                p_lo,
                p_hi,
                q_lo,
                q_hi,
            });
        }
        debug_assert_eq!(pos, expected_len);
        Ok(Self {
            m_wit,
            m_tab,
            root_q,
            layers,
            rem_leaf_eval,
            mult_leaf_eval,
        })
    }
}

pub enum D1bProverTask<'a> {
    Range {
        rem_table: &'a [u32],
        mult_table: &'a [u32],
        m_wit: usize,
        m_tab: usize,
    },
    TuplePublic {
        wit_cols: Vec<&'a [u32]>,
        pub_cols: Vec<&'a [u32]>,
        mult_table: &'a [u32],
    },
}

/// Prove all `D1b` range & tuple-LUT trees in **lockstep** (`1 + sum_{s=0}^{max_m} (s + 1)` rounds total!).
/// Returns `(proofs, tup_betas_for_tuples, z_leaves)`.
pub fn prove_d1b_lockstep_batch_ext10(
    tasks: &[D1bProverTask<'_>],
    tr: &mut Ext10Transcript,
) -> (Vec<D1bRangeExt10Proof>, Vec<Ext10>, Vec<Vec<Ext10>>) {
    let n_trees = tasks.len();
    assert!(n_trees > 0);

    // 1. Squeeze all `tup_beta`s (for TuplePublic tasks) & non-base `alpha`s in ONE verifier turn!
    let mut tup_betas = Vec::new();
    let mut task_beta: Vec<Option<Ext10>> = Vec::with_capacity(n_trees);
    let mut alphas = Vec::with_capacity(n_trees);
    for (idx, task) in tasks.iter().enumerate() {
        let lbl_b = format!("d1b_b_{idx}");
        let lbl_a = format!("d1b_a_{idx}");
        if matches!(task, D1bProverTask::TuplePublic { .. }) {
            let b = tr.squeeze_ext10(lbl_b.as_bytes(), true);
            tup_betas.push(b);
            task_beta.push(Some(b));
        } else {
            task_beta.push(None);
        }
        alphas.push(tr.squeeze_non_base_ext10(lbl_a.as_bytes()));
    }

    // 2. Build all fraction trees in parallel:
    struct TreeData {
        m_wit: usize,
        m_tab: usize,
        p_layers: Vec<Vec<Ext10>>,
        q_layers: Vec<Vec<Ext10>>,
    }

    let mut trees: Vec<TreeData> = tasks
        .par_iter()
        .enumerate()
        .map(|(idx, task)| {
            let alpha = alphas[idx];
            let (m_wit, m_tab, p0, q0) = match task {
                D1bProverTask::Range {
                    rem_table,
                    mult_table,
                    m_wit,
                    m_tab,
                } => {
                    let n_wit = 1usize << *m_wit;
                    let n_tab = 1usize << *m_tab;
                    let mut p0 = vec![Ext10::ZERO; n_wit * 2];
                    let mut q0 = vec![Ext10::ZERO; n_wit * 2];
                    for x in 0..n_wit {
                        p0[x] = Ext10::ONE;
                        q0[x] = alpha.sub(Ext10::from_bb(rem_table[x] % P_U32));
                    }
                    let mask_tab = n_tab - 1;
                    for x in 0..n_wit {
                        if x < n_tab {
                            let m_bb = mult_table[x] % P_U32;
                            p0[n_wit + x] =
                                Ext10::from_bb(if m_bb == 0 { 0 } else { P_U32 - m_bb });
                        }
                        q0[n_wit + x] = alpha.sub(Ext10::from_bb((x & mask_tab) as u32));
                    }
                    (*m_wit, *m_tab, p0, q0)
                }
                D1bProverTask::TuplePublic {
                    wit_cols,
                    pub_cols,
                    mult_table,
                } => {
                    let n_wit = wit_cols[0].len();
                    let n_tab = pub_cols[0].len();
                    let m_wit = n_wit.trailing_zeros() as usize;
                    let m_tab = n_tab.trailing_zeros() as usize;
                    let beta = task_beta[idx].unwrap();
                    let mut b_pows = Vec::with_capacity(wit_cols.len());
                    let mut bp = Ext10::ONE;
                    for _ in 0..wit_cols.len() {
                        b_pows.push(bp);
                        bp = bp.mul(beta);
                    }
                    let mut p0 = vec![Ext10::ZERO; n_wit * 2];
                    let mut q0 = vec![Ext10::ZERO; n_wit * 2];
                    for x in 0..n_wit {
                        p0[x] = Ext10::ONE;
                        let mut acc = Ext10::from_bb(wit_cols[0][x]);
                        for j in 1..wit_cols.len() {
                            acc = acc.add(b_pows[j].scale_bb(wit_cols[j][x]));
                        }
                        q0[x] = alpha.sub(acc);
                    }
                    let mask_tab = n_tab - 1;
                    for x in 0..n_wit {
                        if x < n_tab {
                            let m_bb = mult_table[x] % P_U32;
                            p0[n_wit + x] =
                                Ext10::from_bb(if m_bb == 0 { 0 } else { P_U32 - m_bb });
                        }
                        let xm = x & mask_tab;
                        let mut acc = Ext10::from_bb(pub_cols[0][xm]);
                        for j in 1..pub_cols.len() {
                            acc = acc.add(b_pows[j].scale_bb(pub_cols[j][xm]));
                        }
                        q0[n_wit + x] = alpha.sub(acc);
                    }
                    (m_wit, m_tab, p0, q0)
                }
            };

            let mut p_layers = Vec::with_capacity(m_wit + 2);
            let mut q_layers = Vec::with_capacity(m_wit + 2);
            p_layers.push(p0);
            q_layers.push(q0);
            for _ in 0..=m_wit {
                let prev_p = p_layers.last().unwrap();
                let prev_q = q_layers.last().unwrap();
                let next_len = prev_p.len() / 2;
                let (np, nq): (Vec<Ext10>, Vec<Ext10>) = if next_len >= 1024 {
                    (0..next_len)
                        .into_par_iter()
                        .map(|i| {
                            let (pl, pr) = (prev_p[2 * i], prev_p[2 * i + 1]);
                            let (ql, qr) = (prev_q[2 * i], prev_q[2 * i + 1]);
                            (pl.mul(qr).add(pr.mul(ql)), ql.mul(qr))
                        })
                        .unzip()
                } else {
                    (0..next_len)
                        .map(|i| {
                            let (pl, pr) = (prev_p[2 * i], prev_p[2 * i + 1]);
                            let (ql, qr) = (prev_q[2 * i], prev_q[2 * i + 1]);
                            (pl.mul(qr).add(pr.mul(ql)), ql.mul(qr))
                        })
                        .unzip()
                };
                p_layers.push(np);
                q_layers.push(nq);
            }
            TreeData {
                m_wit,
                m_tab,
                p_layers,
                q_layers,
            }
        })
        .collect();

    let root_qs: Vec<Ext10> = trees
        .iter()
        .map(|t| t.q_layers.last().unwrap()[0])
        .collect();
    tr.absorb_ext10_slice(b"d1b_roots_q", &root_qs);

    let max_m = trees.iter().map(|t| t.m_wit).max().unwrap();
    let mut cur_pts: Vec<Vec<Ext10>> = vec![Vec::new(); n_trees];
    let mut layer_vecs: Vec<Vec<D1bLayerExt10Proof>> = trees
        .iter()
        .map(|t| Vec::with_capacity(t.m_wit + 1))
        .collect();
    let two = Ext10::from_bb(2);

    // `etas` for `step = 0`: squeezed right after `root_qs`!
    let mut cur_etas = tr.squeeze_ext10_vec(b"d1b_etas_s0", n_trees, true);

    for step in 0..=max_m {
        let active: Vec<usize> = (0..n_trees).filter(|&i| step <= trees[i].m_wit).collect();

        struct StepWork {
            eq_cur: Vec<Ext10>,
            pl_cur: Vec<Ext10>,
            pr_cur: Vec<Ext10>,
            ql_cur: Vec<Ext10>,
            qr_cur: Vec<Ext10>,
            eta: Ext10,
            rounds: Vec<[Ext10; 3]>,
            sum_chals: Vec<Ext10>,
        }

        let mut works: Vec<Option<StepWork>> = (0..n_trees).map(|_| None).collect();
        let built: Vec<(usize, StepWork)> = active
            .par_iter()
            .enumerate()
            .map(|(a_pos, &t_idx)| {
                let td = &trees[t_idx];
                let child_lvl = td.m_wit - step;
                let cp = &td.p_layers[child_lvl];
                let cq = &td.q_layers[child_lvl];
                let half = 1usize << step;
                let pl_cur = (0..half).map(|i| cp[2 * i]).collect();
                let pr_cur = (0..half).map(|i| cp[2 * i + 1]).collect();
                let ql_cur = (0..half).map(|i| cq[2 * i]).collect();
                let qr_cur = (0..half).map(|i| cq[2 * i + 1]).collect();
                let eq_cur = build_eq_table_lsb_ext10(&cur_pts[t_idx]);
                (
                    t_idx,
                    StepWork {
                        eq_cur,
                        pl_cur,
                        pr_cur,
                        ql_cur,
                        qr_cur,
                        eta: cur_etas[a_pos],
                        rounds: Vec::with_capacity(step),
                        sum_chals: Vec::with_capacity(step),
                    },
                )
            })
            .collect();
        for (t_idx, w) in built {
            works[t_idx] = Some(w);
        }

        for _r in 0..step {
            let msgs: Vec<(usize, [Ext10; 3])> = active
                .par_iter()
                .map(|&t_idx| {
                    let w = works[t_idx].as_ref().unwrap();
                    let h2 = w.eq_cur.len() / 2;
                    let eta = w.eta;
                    let eval_idx = |idx: usize| -> [Ext10; 3] {
                        let (e0, e1) = (w.eq_cur[2 * idx], w.eq_cur[2 * idx + 1]);
                        let de = e1.sub(e0);
                        let e2 = e0.add(two.mul(de));
                        let (pl0, pl1) = (w.pl_cur[2 * idx], w.pl_cur[2 * idx + 1]);
                        let dpl = pl1.sub(pl0);
                        let pl2 = pl0.add(two.mul(dpl));
                        let (pr0, pr1) = (w.pr_cur[2 * idx], w.pr_cur[2 * idx + 1]);
                        let dpr = pr1.sub(pr0);
                        let pr2 = pr0.add(two.mul(dpr));
                        let (ql0, ql1) = (w.ql_cur[2 * idx], w.ql_cur[2 * idx + 1]);
                        let dql = ql1.sub(ql0);
                        let ql2 = ql0.add(two.mul(dql));
                        let (qr0, qr1) = (w.qr_cur[2 * idx], w.qr_cur[2 * idx + 1]);
                        let dqr = qr1.sub(qr0);
                        let qr2 = qr0.add(two.mul(dqr));
                        [
                            e0.mul(pl0.mul(qr0).add(pr0.mul(ql0)).add(eta.mul(ql0.mul(qr0)))),
                            e2.mul(pl2.mul(qr2).add(pr2.mul(ql2)).add(eta.mul(ql2.mul(qr2)))),
                            de.mul(dpl.mul(dqr).add(dpr.mul(dql)).add(eta.mul(dql.mul(dqr)))),
                        ]
                    };
                    let msg = if h2 >= 2048 {
                        (0..h2).into_par_iter().map(eval_idx).reduce(
                            || [Ext10::ZERO; 3],
                            |a, b| [a[0].add(b[0]), a[1].add(b[1]), a[2].add(b[2])],
                        )
                    } else {
                        let mut acc = [Ext10::ZERO; 3];
                        for idx in 0..h2 {
                            let x = eval_idx(idx);
                            for k in 0..3 {
                                acc[k] = acc[k].add(x[k]);
                            }
                        }
                        acc
                    };
                    (t_idx, msg)
                })
                .collect();

            let mut flat = Vec::with_capacity(msgs.len() * 3);
            for &(_, m) in &msgs {
                flat.extend_from_slice(&m);
            }
            tr.absorb_ext10_slice(b"d1b_cubic", &flat);
            let chs = tr.squeeze_ext10_vec(b"d1b_ch", active.len(), true);

            let fold_jobs: Vec<(usize, [Ext10; 3], Ext10)> = msgs
                .into_iter()
                .zip(chs)
                .map(|((t_idx, m), ch)| (t_idx, m, ch))
                .collect();

            works.par_iter_mut().enumerate().for_each(|(t_idx, opt_w)| {
                if let Some(w) = opt_w {
                    let &(_, m, ch) = fold_jobs.iter().find(|&&(ti, _, _)| ti == t_idx).unwrap();
                    w.rounds.push(m);
                    w.sum_chals.push(ch);
                    w.eq_cur = fold_ext10(&w.eq_cur, ch);
                    w.pl_cur = fold_ext10(&w.pl_cur, ch);
                    w.pr_cur = fold_ext10(&w.pr_cur, ch);
                    w.ql_cur = fold_ext10(&w.ql_cur, ch);
                    w.qr_cur = fold_ext10(&w.qr_cur, ch);
                }
            });
        }

        // Terminal `(p_lo, p_hi, q_lo, q_hi)` across all active trees -> squeeze `r_bit`s + next step's `eta`s in ONE turn!
        let mut flat_pq = Vec::with_capacity(active.len() * 4);
        for &t_idx in &active {
            let w = works[t_idx].as_ref().unwrap();
            flat_pq.extend_from_slice(&[w.pl_cur[0], w.pr_cur[0], w.ql_cur[0], w.qr_cur[0]]);
        }
        tr.absorb_ext10_slice(b"d1b_pq", &flat_pq);

        let rbits = tr.squeeze_ext10_vec(b"d1b_rbits", active.len(), true);
        let next_active_cnt = (0..n_trees).filter(|&i| step < trees[i].m_wit).count();
        cur_etas = if next_active_cnt > 0 {
            tr.squeeze_ext10_vec(b"d1b_etas_next", next_active_cnt, true)
        } else {
            Vec::new()
        };

        for (&t_idx, &rb) in active.iter().zip(rbits.iter()) {
            let w = works[t_idx].take().unwrap();
            let (p_lo, p_hi, q_lo, q_hi) = (w.pl_cur[0], w.pr_cur[0], w.ql_cur[0], w.qr_cur[0]);
            let mut next_pt = Vec::with_capacity(step + 1);
            next_pt.push(rb);
            next_pt.extend_from_slice(&w.sum_chals);
            cur_pts[t_idx] = next_pt;
            layer_vecs[t_idx].push(D1bLayerExt10Proof {
                rounds: w.rounds,
                p_lo,
                p_hi,
                q_lo,
                q_hi,
            });
            // Free large child layer immediately to keep memory tiny:
            let child_lvl = trees[t_idx].m_wit - step;
            trees[t_idx].p_layers[child_lvl] = Vec::new();
            trees[t_idx].q_layers[child_lvl] = Vec::new();
        }
    }

    // 3. Evaluate terminal leaf MLEs in parallel & absorb into `tr`:
    let leaf_evals: Vec<(Ext10, Ext10, Vec<Ext10>)> = tasks
        .par_iter()
        .enumerate()
        .map(|(idx, task)| {
            let m_wit = trees[idx].m_wit;
            let m_tab = trees[idx].m_tab;
            let z_leaf = cur_pts[idx][..m_wit].to_vec();
            match task {
                D1bProverTask::Range {
                    rem_table,
                    mult_table,
                    ..
                } => (
                    mle_eval_bb_at_ext10(rem_table, &z_leaf),
                    mle_eval_bb_at_ext10(mult_table, &z_leaf[..m_tab]),
                    z_leaf,
                ),
                D1bProverTask::TuplePublic {
                    wit_cols,
                    mult_table,
                    ..
                } => {
                    let beta = task_beta[idx].unwrap();
                    let mut bp = Ext10::ONE;
                    let mut wev = Ext10::ZERO;
                    for col in wit_cols {
                        wev = wev.add(bp.mul(mle_eval_bb_at_ext10(col, &z_leaf)));
                        bp = bp.mul(beta);
                    }
                    let mev = mle_eval_bb_at_ext10(mult_table, &z_leaf[..m_tab]);
                    (wev, mev, z_leaf)
                }
            }
        })
        .collect();

    let mut flat_leaves = Vec::with_capacity(n_trees * 2);
    let mut proofs = Vec::with_capacity(n_trees);
    let mut z_leaves = Vec::with_capacity(n_trees);
    for (idx, (rem_ev, mult_ev, zl)) in leaf_evals.into_iter().enumerate() {
        flat_leaves.push(rem_ev);
        flat_leaves.push(mult_ev);
        proofs.push(D1bRangeExt10Proof {
            m_wit: trees[idx].m_wit,
            m_tab: trees[idx].m_tab,
            root_q: root_qs[idx],
            layers: std::mem::take(&mut layer_vecs[idx]),
            rem_leaf_eval: rem_ev,
            mult_leaf_eval: mult_ev,
        });
        z_leaves.push(zl);
    }
    tr.absorb_ext10_slice(b"d1b_leaf_evs", &flat_leaves);

    (proofs, tup_betas, z_leaves)
}

pub enum D1bVerifierSpec<'a> {
    Range {
        m_wit: usize,
        m_tab: usize,
    },
    TuplePublic {
        m_wit: usize,
        m_tab: usize,
        pub_cols: Vec<&'a [u32]>,
    },
}

/// Verify all `D1bRangeExt10Proof`s in lockstep, returning `(tup_betas, z_leaves)`.
pub fn verify_d1b_lockstep_batch_ext10(
    specs: &[D1bVerifierSpec<'_>],
    proofs: &[&D1bRangeExt10Proof],
    tr: &mut Ext10Transcript,
) -> Result<(Vec<Ext10>, Vec<Vec<Ext10>>), String> {
    let n_trees = specs.len();
    if n_trees == 0 || proofs.len() != n_trees {
        return Err("D1b batch count mismatch".into());
    }
    for (sp, prf) in specs.iter().zip(proofs.iter()) {
        let (ew, et, is_tup) = match sp {
            D1bVerifierSpec::Range { m_wit, m_tab } => (*m_wit, *m_tab, false),
            D1bVerifierSpec::TuplePublic {
                m_wit,
                m_tab,
                pub_cols,
            } => {
                let tab_len = 1usize << *m_tab;
                if pub_cols.is_empty()
                    || pub_cols
                        .iter()
                        .any(|c| c.len() != tab_len || c.iter().any(|&v| v >= P_U32))
                {
                    return Err("tuple public table size or canonicality mismatch".into());
                }
                (*m_wit, *m_tab, true)
            }
        };
        if prf.m_wit != ew || prf.m_tab != et || prf.layers.len() != ew + 1 {
            return Err("D1b dimension or layer count mismatch".into());
        }
        if prf.root_q.is_zero() {
            return Err(if is_tup {
                "D1b tuple root_q == 0".into()
            } else {
                "D1b root_q == 0".into()
            });
        }
        for (s, lyr) in prf.layers.iter().enumerate() {
            if lyr.rounds.len() != s {
                return Err("D1b round count mismatch".into());
            }
        }
    }

    let mut tup_betas = Vec::new();
    let mut task_beta = Vec::with_capacity(n_trees);
    let mut alphas = Vec::with_capacity(n_trees);
    for (idx, sp) in specs.iter().enumerate() {
        let lbl_b = format!("d1b_b_{idx}");
        let lbl_a = format!("d1b_a_{idx}");
        if matches!(sp, D1bVerifierSpec::TuplePublic { .. }) {
            let b = tr.squeeze_ext10(lbl_b.as_bytes(), true);
            tup_betas.push(b);
            task_beta.push(Some(b));
        } else {
            task_beta.push(None);
        }
        alphas.push(tr.squeeze_non_base_ext10(lbl_a.as_bytes()));
    }

    let root_qs: Vec<Ext10> = proofs.iter().map(|p| p.root_q).collect();
    tr.absorb_ext10_slice(b"d1b_roots_q", &root_qs);

    let max_m = proofs.iter().map(|p| p.m_wit).max().unwrap();
    let mut cur_pts: Vec<Vec<Ext10>> = vec![Vec::new(); n_trees];
    let mut cur_ps = vec![Ext10::ZERO; n_trees];
    let mut cur_qs = root_qs;
    let mut cur_etas = tr.squeeze_ext10_vec(b"d1b_etas_s0", n_trees, true);

    for step in 0..=max_m {
        let active: Vec<usize> = (0..n_trees).filter(|&i| step <= proofs[i].m_wit).collect();
        let mut sigmas: Vec<Ext10> = active
            .iter()
            .enumerate()
            .map(|(a_pos, &t_idx)| cur_ps[t_idx].add(cur_etas[a_pos].mul(cur_qs[t_idx])))
            .collect();
        let mut sum_chals: Vec<Vec<Ext10>> = vec![Vec::with_capacity(step); active.len()];

        for r in 0..step {
            let mut flat = Vec::with_capacity(active.len() * 3);
            for &t_idx in &active {
                flat.extend_from_slice(&proofs[t_idx].layers[step].rounds[r]);
            }
            tr.absorb_ext10_slice(b"d1b_cubic", &flat);
            let chs = tr.squeeze_ext10_vec(b"d1b_ch", active.len(), true);
            for (a_pos, (&t_idx, &ch)) in active.iter().zip(chs.iter()).enumerate() {
                let [p0, p2, p_inf] = proofs[t_idx].layers[step].rounds[r];
                let p1 = sigmas[a_pos].sub(p0);
                sigmas[a_pos] = eval_cubic_zero_one_two_inf_ext10(p0, p1, p2, p_inf, ch);
                sum_chals[a_pos].push(ch);
            }
        }

        let mut flat_pq = Vec::with_capacity(active.len() * 4);
        for &t_idx in &active {
            let lyr = &proofs[t_idx].layers[step];
            flat_pq.extend_from_slice(&[lyr.p_lo, lyr.p_hi, lyr.q_lo, lyr.q_hi]);
        }
        tr.absorb_ext10_slice(b"d1b_pq", &flat_pq);

        for (a_pos, &t_idx) in active.iter().enumerate() {
            let lyr = &proofs[t_idx].layers[step];
            let eq_ev = eq_mle_ext10(&cur_pts[t_idx], &sum_chals[a_pos]);
            let num_v = lyr.p_lo.mul(lyr.q_hi).add(lyr.p_hi.mul(lyr.q_lo));
            let den_v = lyr.q_lo.mul(lyr.q_hi);
            if sigmas[a_pos] != eq_ev.mul(num_v.add(cur_etas[a_pos].mul(den_v))) {
                return Err(match specs[t_idx] {
                    D1bVerifierSpec::TuplePublic { .. } => {
                        "D1b tuple terminal layer check failed".into()
                    }
                    D1bVerifierSpec::Range { .. } => {
                        format!("D1b terminal layer check failed at step {step}")
                    }
                });
            }
        }

        let rbits = tr.squeeze_ext10_vec(b"d1b_rbits", active.len(), true);
        let next_active_cnt = (0..n_trees).filter(|&i| step < proofs[i].m_wit).count();
        cur_etas = if next_active_cnt > 0 {
            tr.squeeze_ext10_vec(b"d1b_etas_next", next_active_cnt, true)
        } else {
            Vec::new()
        };

        for (a_pos, (&t_idx, &rb)) in active.iter().zip(rbits.iter()).enumerate() {
            let lyr = &proofs[t_idx].layers[step];
            cur_ps[t_idx] = lyr.p_lo.add(rb.mul(lyr.p_hi.sub(lyr.p_lo)));
            cur_qs[t_idx] = lyr.q_lo.add(rb.mul(lyr.q_hi.sub(lyr.q_lo)));
            let mut next_pt = Vec::with_capacity(step + 1);
            next_pt.push(rb);
            next_pt.extend_from_slice(&sum_chals[a_pos]);
            cur_pts[t_idx] = next_pt;
        }
    }

    let mut flat_leaves = Vec::with_capacity(n_trees * 2);
    for prf in proofs {
        flat_leaves.push(prf.rem_leaf_eval);
        flat_leaves.push(prf.mult_leaf_eval);
    }
    tr.absorb_ext10_slice(b"d1b_leaf_evs", &flat_leaves);

    let z_leaves_res: Result<Vec<Vec<Ext10>>, String> = (0..n_trees)
        .into_par_iter()
        .map(|idx| {
            let sp = &specs[idx];
            let prf = proofs[idx];
            let z_leaf = &cur_pts[idx][..prf.m_wit];
            let z_side = cur_pts[idx][prf.m_wit];
            let mut sub_zero = Ext10::ONE;
            for &zb in &z_leaf[prf.m_tab..] {
                sub_zero = sub_zero.mul(Ext10::ONE.sub(zb));
            }
            let p_tab = sub_zero.mul(prf.mult_leaf_eval).neg();
            let tab_ev = match sp {
                D1bVerifierSpec::Range { m_tab, .. } => {
                    let mut iota = Ext10::ZERO;
                    for (bit, &zb) in z_leaf[..*m_tab].iter().enumerate() {
                        iota = iota.add(zb.scale_bb(1u32 << bit));
                    }
                    iota
                }
                D1bVerifierSpec::TuplePublic {
                    m_tab, pub_cols, ..
                } => {
                    let eq_tab = build_eq_table_lsb_ext10(&z_leaf[..*m_tab]);
                    let beta = task_beta[idx].unwrap();
                    let mut bp = Ext10::ONE;
                    let mut pev = Ext10::ZERO;
                    for col in pub_cols {
                        let ce = dot_ext10_bb(&eq_tab, col);
                        pev = pev.add(bp.mul(ce));
                        bp = bp.mul(beta);
                    }
                    pev
                }
            };
            let q_wit = alphas[idx].sub(prf.rem_leaf_eval);
            let q_tab = alphas[idx].sub(tab_ev);
            let exp_p =
                eq_lin_ext10(z_side, Ext10::ZERO).add(eq_lin_ext10(z_side, Ext10::ONE).mul(p_tab));
            let exp_q = eq_lin_ext10(z_side, Ext10::ZERO)
                .mul(q_wit)
                .add(eq_lin_ext10(z_side, Ext10::ONE).mul(q_tab));
            if cur_ps[idx] != exp_p || cur_qs[idx] != exp_q {
                return Err("D1b leaf consistency check failed".into());
            }
            Ok(z_leaf.to_vec())
        })
        .collect();
    let z_leaves = z_leaves_res?;

    Ok((tup_betas, z_leaves))
}

// ================================================================================================
// §4. Progressive Shift-Batched Johnson-Radius WHIR Cascade (`PublicWeight` & `Online` Shared Core)
// ================================================================================================

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct WhirCascadeLevelProofExt10 {
    pub tree_nonce: [u8; 32],
    pub root: Digest400,
    pub ood_evals: [Ext10; 2],
    pub lockstep_sc: Vec<[Ext10; 3]>,
    pub opened_fibers: Vec<Ext10>,
    pub multiproof: MerkleMultiProof50,
}

impl WhirCascadeLevelProofExt10 {
    pub fn write_to(&self, out: &mut Vec<u8>) {
        out.extend_from_slice(&self.tree_nonce);
        out.extend_from_slice(&self.root);
        out.push(self.lockstep_sc.len() as u8);
        let mut lhdr = Vec::with_capacity(2 + self.lockstep_sc.len() * 3);
        lhdr.extend_from_slice(&self.ood_evals);
        for r in &self.lockstep_sc {
            lhdr.extend_from_slice(r);
        }
        pack_ext10_slice(&lhdr, out);
        pack_ext10_slice(&self.opened_fibers, out);
        self.multiproof.write_to(out);
    }

    pub fn read_from(cur: &mut ByteCursor<'_>) -> Result<Self, String> {
        let tree_nonce = cur.read_arr32()?;
        let root = read_digest50(cur)?;
        let n_lsc = cur.read_u8()? as usize;
        if n_lsc == 0 || n_lsc > 6 {
            return Err("invalid WhirCascadeLevelProofExt10 lockstep_sc len".into());
        }
        let lhdr = unpack_ext10_slice(cur, 2 + n_lsc * 3)?;
        if lhdr.len() != 2 + n_lsc * 3 {
            return Err("WhirCascadeLevelProofExt10 lhdr len mismatch".into());
        }
        let ood_evals = [lhdr[0], lhdr[1]];
        let lockstep_sc = (0..n_lsc)
            .map(|i| [lhdr[2 + 3 * i], lhdr[2 + 3 * i + 1], lhdr[2 + 3 * i + 2]])
            .collect();
        let opened_fibers = unpack_ext10_slice(cur, 1 << 16)?;
        let multiproof = MerkleMultiProof50::read_from(cur)?;
        Ok(Self {
            tree_nonce,
            root,
            ood_evals,
            lockstep_sc,
            opened_fibers,
            multiproof,
        })
    }
}

#[inline]
fn hash_fold_fiber_cshake50(
    leaf_dom: &[u8],
    tree_nonce: &[u8; 32],
    stage: usize,
    f_idx: usize,
    vals: &[Ext10],
) -> Digest400 {
    let mut buf = Vec::with_capacity(32 + 5 + vals.len() * 40);
    buf.extend_from_slice(tree_nonce);
    buf.push(stage as u8);
    buf.extend_from_slice(&(f_idx as u32).to_le_bytes());
    for v in vals {
        buf.extend_from_slice(&v.to_bytes());
    }
    cshake256_50(leaf_dom, &buf)
}

/// Squeeze `count` distinct sorted fiber indices in `[0, n_fibers)` AND `count` uniform sub-positions
/// in `[0, 1 << k0)` from a single transcript label (`1` oracle call!).
pub fn squeeze_stage0_fibers_and_subs(
    tr: &mut Ext10Transcript,
    label: &[u8],
    n_fibers: usize,
    k0: usize,
    count: usize,
) -> (Vec<usize>, Vec<usize>) {
    let f_indices = tr.squeeze_distinct_indices(label, n_fibers, count);
    let sub_mask = (1usize << k0) - 1;
    let sub_lbl = [label, b"_sub"].concat();
    let sub_raw = tr.squeeze_ext10_vec(&sub_lbl, count.div_ceil(10), false);
    let mut subs = Vec::with_capacity(count);
    for x in &sub_raw {
        for &limb in &x.0 {
            if subs.len() < count {
                subs.push((limb as usize) & sub_mask);
            }
        }
    }
    (f_indices, subs)
}

pub struct ProgressiveCascadeDomains<'a> {
    pub leaf_dom: &'a [u8],
    pub node_dom: &'a [u8],
}

/// Shared prover for progressive shift-batched WHIR cascade (`stages: &[(blowup, step_vars, queries)]`).
/// At `r == 1` (immediately after Stage-1's commitment root is absorbed into `tr`), invokes `open_s0_cb`
/// with the sorted unique Stage-0 column indices `col_idx = f_idx + sub_pos * n_fibers_0` so Stage-0
/// column values + multiproof are committed into `tr` BEFORE `tau_shift` is squeezed!
pub fn prove_progressive_whir_cascade<F>(
    mut cur_poly: Vec<Ext10>,
    zeta: &[Ext10],
    stages: &[(usize, usize, usize)],
    doms: ProgressiveCascadeDomains<'_>,
    deterministic_nonces: bool,
    mut open_s0_cb: F,
    tr: &mut Ext10Transcript,
) -> (Vec<WhirCascadeLevelProofExt10>, Vec<Ext10>)
where
    F: FnMut(&[usize], &mut Ext10Transcript),
{
    let w0_bits = cur_poly.len().trailing_zeros() as usize;
    assert_eq!(zeta.len(), w0_bits);
    let mut w_acc = build_eq_table_lsb_ext10(zeta);

    struct BuiltStage {
        level: CosetLevelExt10,
        kr: usize,
        t_queries: usize,
        tree_nonce: [u8; 32],
        cw: Vec<Ext10>,
        tree: Vec<Vec<Digest400>>,
        root: Digest400,
        ood_evals: [Ext10; 2],
        lockstep_sc: Vec<[Ext10; 3]>,
        alphas: Vec<Ext10>,
        opened_fibers: Vec<Ext10>,
        multiproof: Option<MerkleMultiProof50>,
    }

    let mut built_stages: Vec<BuiltStage> = Vec::with_capacity(stages.len());
    let mut nonce_rng = CShakeRng::from_seed(b"QW35-24L-CASCADE-NONCE-V2", &os_random_seed_32());
    let mut rem_vars = w0_bits;

    for (r, &(blow, kr, t_q)) in stages.iter().enumerate() {
        let log_n = rem_vars + (blow.trailing_zeros() as usize);
        let level = CosetLevelExt10::new(log_n);
        let cw = encode_ext10_on_coset_fast(&level, &cur_poly);
        let n_fibers = level.n_pts >> kr;
        let mut tree_nonce = [0u8; 32];
        if deterministic_nonces {
            tree_nonce[0] = r as u8;
            tree_nonce[1] = log_n as u8;
        } else {
            nonce_rng.fill_bytes(&mut tree_nonce);
        }
        let leaves: Vec<Digest400> = (0..n_fibers)
            .into_par_iter()
            .map(|f_idx| {
                let js = level.fiber_point_indices(kr, f_idx);
                let fv: Vec<Ext10> = js.into_iter().map(|j| cw[j]).collect();
                hash_fold_fiber_cshake50(doms.leaf_dom, &tree_nonce, r, f_idx, &fv)
            })
            .collect();
        let tree = build_merkle_tree50(doms.node_dom, &tree_nonce, leaves);
        let root = tree.last().unwrap()[0];
        tr.absorb_nonce32(b"whir_fnonce", &tree_nonce);
        tr.absorb_digest50(b"whir_froot", &root);

        // If `r >= 1`, `root_r` is now committed -> squeeze Stage `(r - 1)`'s queries + Stage `r`'s OODs in ONE turn!
        let (prev_y_pts, z0, z1) = if r >= 1 {
            let prev = &mut built_stages[r - 1];
            let prev_n_fib = prev.level.n_pts >> prev.kr;
            let f_indices = if r == 1 {
                let (fi, subs) = squeeze_stage0_fibers_and_subs(
                    tr,
                    b"whir_q_s0",
                    prev_n_fib,
                    prev.kr,
                    prev.t_queries,
                );
                let z0 = tr.squeeze_non_base_ext10(b"whir_z0");
                let z1 = tr.squeeze_non_base_ext10(b"whir_z1");
                let mut s0_cols: Vec<usize> = fi
                    .iter()
                    .zip(subs.iter())
                    .map(|(&f, &s)| f + s * prev_n_fib)
                    .collect();
                s0_cols.sort_unstable();
                open_s0_cb(&s0_cols, tr);
                (fi, z0, z1)
            } else {
                let fi = tr.squeeze_distinct_indices(b"whir_q_st", prev_n_fib, prev.t_queries);
                let z0 = tr.squeeze_non_base_ext10(b"whir_z0");
                let z1 = tr.squeeze_non_base_ext10(b"whir_z1");
                (fi, z0, z1)
            };
            let (fi, z0, z1) = f_indices;
            let b_len = 1usize << prev.kr;
            let mut opened = Vec::with_capacity(fi.len() * b_len);
            for &f_idx in &fi {
                for j in prev.level.fiber_point_indices(prev.kr, f_idx) {
                    opened.push(prev.cw[j]);
                }
            }
            let mp = MerkleMultiProof50::build(&prev.tree, &fi);
            tr.absorb_ext10_slice(b"whir_f_open", &opened);
            let folded_lvl = prev.level.fold(prev.kr);
            let y_pts: Vec<u32> = fi.iter().map(|&f_idx| folded_lvl.point(f_idx)).collect();
            prev.opened_fibers = opened;
            prev.multiproof = Some(mp);
            // Free `prev.cw` and `prev.tree` immediately:
            prev.cw = Vec::new();
            prev.tree = Vec::new();
            (Some(y_pts), z0, z1)
        } else {
            let z0 = tr.squeeze_non_base_ext10(b"whir_z0");
            let z1 = tr.squeeze_non_base_ext10(b"whir_z1");
            (None, z0, z1)
        };

        let o0 = eval_poly_ext10(&cur_poly, z0);
        let o1 = eval_poly_ext10(&cur_poly, z1);
        tr.absorb_ext10(b"whir_o0", o0);
        tr.absorb_ext10(b"whir_o1", o1);

        let tau_shift = if prev_y_pts.is_some() {
            Some(tr.squeeze_ext10(b"whir_tau_sh", true))
        } else {
            None
        };
        let t0 = tr.squeeze_ext10(b"whir_t0", true);
        let t1 = tr.squeeze_ext10(b"whir_t1", true);

        if let (Some(y_pts), Some(t_sh)) = (prev_y_pts, tau_shift) {
            add_shift_monomials_to_w_acc(&mut w_acc, &y_pts, t_sh);
        }
        let m0 = build_monomial_tensor_ext10(z0, rem_vars);
        let m1 = build_monomial_tensor_ext10(z1, rem_vars);
        w_acc
            .par_iter_mut()
            .enumerate()
            .for_each(|(u, w)| *w = w.add(t0.mul(m0[u])).add(t1.mul(m1[u])));

        let mut sc = Vec::with_capacity(kr);
        let mut alphas = Vec::with_capacity(kr);
        for _ in 0..kr {
            let half = cur_poly.len() / 2;
            let eval_l = |u: usize| -> [Ext10; 3] {
                let (w0, w1) = (w_acc[2 * u], w_acc[2 * u + 1]);
                let (f0, f1) = (cur_poly[2 * u], cur_poly[2 * u + 1]);
                let dw = w1.sub(w0);
                let df = f1.sub(f0);
                [w0.mul(f0), w0.mul(df).add(dw.mul(f0)), dw.mul(df)]
            };
            let poly = if half >= 2048 {
                (0..half).into_par_iter().map(eval_l).reduce(
                    || [Ext10::ZERO; 3],
                    |a, b| [a[0].add(b[0]), a[1].add(b[1]), a[2].add(b[2])],
                )
            } else {
                let mut acc = [Ext10::ZERO; 3];
                for u in 0..half {
                    let x = eval_l(u);
                    for k in 0..3 {
                        acc[k] = acc[k].add(x[k]);
                    }
                }
                acc
            };
            tr.absorb_ext10_slice(b"whir_lsc", &poly);
            let alpha = tr.squeeze_ext10(b"whir_alpha", true);
            sc.push(poly);
            alphas.push(alpha);
            w_acc = fold_ext10(&w_acc, alpha);
            cur_poly = fold_ext10(&cur_poly, alpha);
        }
        rem_vars -= kr;

        built_stages.push(BuiltStage {
            level,
            kr,
            t_queries: t_q,
            tree_nonce,
            cw,
            tree,
            root,
            ood_evals: [o0, o1],
            lockstep_sc: sc,
            alphas,
            opened_fibers: Vec::new(),
            multiproof: None,
        });
    }

    // Absorb `final_poly` (`len = 2^{rem_vars} = 128`) -> squeeze last stage's queries!
    tr.absorb_ext10_slice(b"whir_fpoly", &cur_poly);
    {
        let last = built_stages.last_mut().unwrap();
        let last_n_fib = last.level.n_pts >> last.kr;
        let fi = tr.squeeze_distinct_indices(b"whir_q_fin", last_n_fib, last.t_queries);
        let b_len = 1usize << last.kr;
        let mut opened = Vec::with_capacity(fi.len() * b_len);
        for &f_idx in &fi {
            for j in last.level.fiber_point_indices(last.kr, f_idx) {
                opened.push(last.cw[j]);
            }
        }
        let mp = MerkleMultiProof50::build(&last.tree, &fi);
        let _ = &last.alphas;
        last.opened_fibers = opened;
        last.multiproof = Some(mp);
    }

    let level_proofs = built_stages
        .into_iter()
        .map(|bs| WhirCascadeLevelProofExt10 {
            tree_nonce: bs.tree_nonce,
            root: bs.root,
            ood_evals: bs.ood_evals,
            lockstep_sc: bs.lockstep_sc,
            opened_fibers: bs.opened_fibers,
            multiproof: bs.multiproof.unwrap(),
        })
        .collect();

    (level_proofs, cur_poly)
}

/// Shared verifier for progressive shift-batched WHIR cascade (`0` large NTTs!).
/// Returns total Merkle hashes evaluated (`leaf_hashes + internal_hashes`) across the cascade + Stage 0.
#[allow(clippy::too_many_arguments)]
pub fn verify_progressive_whir_cascade<F>(
    f0_at_zeta: Ext10,
    zeta: &[Ext10],
    stages: &[(usize, usize, usize)],
    doms: ProgressiveCascadeDomains<'_>,
    cascade_levels: &[WhirCascadeLevelProofExt10],
    final_poly: &[Ext10],
    mut verify_s0_cb: F,
    tr: &mut Ext10Transcript,
) -> Result<usize, String>
where
    F: FnMut(&[usize], &mut Ext10Transcript) -> Result<(BTreeMap<usize, Ext10>, usize), String>,
{
    let w0_bits = zeta.len();
    if cascade_levels.len() != stages.len() {
        return Err("WHIR cascade level count mismatch".into());
    }
    let tot_k: usize = stages.iter().map(|s| s.1).sum();
    let w_final = 1usize << (w0_bits - tot_k);
    if final_poly.len() != w_final {
        return Err("WHIR final_poly length mismatch".into());
    }

    let mut merkle_hashes = 0usize;
    let mut lsc_running = f0_at_zeta;
    let mut ood_records: Vec<(usize, Ext10, Ext10, Ext10, Ext10)> =
        Vec::with_capacity(stages.len());
    let mut shift_records: Vec<(usize, Vec<u32>, Ext10)> = Vec::with_capacity(stages.len());
    let mut stage_alphas: Vec<Vec<Ext10>> = Vec::with_capacity(stages.len());
    let mut stage_levels: Vec<CosetLevelExt10> = Vec::with_capacity(stages.len());
    let mut all_alphas: Vec<Ext10> = Vec::with_capacity(tot_k);
    let mut rem_vars = w0_bits;

    let verify_and_fold_stage_fibers = |r_prev: usize,
                                        cl_prev: &WhirCascadeLevelProofExt10,
                                        lvl_prev: &CosetLevelExt10,
                                        kr_prev: usize,
                                        alphas_prev: &[Ext10],
                                        f_indices: &[usize],
                                        s0_check: Option<(&[usize], &BTreeMap<usize, Ext10>)>|
     -> Result<(Vec<u32>, Vec<Ext10>, usize), String> {
        let b_len = 1usize << kr_prev;
        let n_fibers = lvl_prev.n_pts >> kr_prev;
        if cl_prev.opened_fibers.len() != f_indices.len() * b_len {
            return Err(format!(
                "WHIR cascade stage {r_prev} opened_fibers len mismatch"
            ));
        }
        let f_hashes: Vec<Digest400> = (0..f_indices.len())
            .into_par_iter()
            .map(|ui| {
                let fv = &cl_prev.opened_fibers[ui * b_len..(ui + 1) * b_len];
                hash_fold_fiber_cshake50(
                    doms.leaf_dom,
                    &cl_prev.tree_nonce,
                    r_prev,
                    f_indices[ui],
                    fv,
                )
            })
            .collect();
        let int_h = cl_prev
            .multiproof
            .verify_counted(
                doms.node_dom,
                &cl_prev.tree_nonce,
                &cl_prev.root,
                n_fibers,
                f_indices,
                &f_hashes,
            )
            .ok_or_else(|| format!("WHIR cascade stage {r_prev} Merkle multiproof failed"))?;

        if let Some((subs, s0_map)) = s0_check {
            for (ui, (&f_idx, &sub_p)) in f_indices.iter().zip(subs.iter()).enumerate() {
                let col_idx = f_idx + sub_p * n_fibers;
                let want = s0_map[&col_idx];
                if cl_prev.opened_fibers[ui * b_len + sub_p] != want {
                    return Err("WHIR Stage-0 column-to-CommitF0 consistency failed".into());
                }
            }
        }

        let b_inv = binv(b_len as u32).unwrap();
        let (_, zeta_r) = lvl_prev.fiber_base_and_zeta(kr_prev, 0);
        let zeta_inv = bpow(zeta_r, (b_len - 1) as u64);
        let mut z_inv_pows = Vec::with_capacity((b_len / 2).max(1));
        let mut cz = 1u32;
        for _ in 0..(b_len / 2).max(1) {
            z_inv_pows.push(cz);
            cz = bmul(cz, zeta_inv);
        }
        let x0s: Vec<u32> = f_indices
            .iter()
            .map(|&f_idx| lvl_prev.fiber_base_and_zeta(kr_prev, f_idx).0)
            .collect();
        let x0_invs = batch_invert_bb(&x0s);
        let eq_alpha = build_eq_table_lsb_ext10(alphas_prev);

        let folded_vals: Vec<Ext10> = (0..f_indices.len())
            .into_par_iter()
            .map(|ui| {
                let fv = &cl_prev.opened_fibers[ui * b_len..(ui + 1) * b_len];
                fold_fiber_ext10(fv, kr_prev, x0_invs[ui], &z_inv_pows, b_inv, &eq_alpha)
            })
            .collect();
        let folded_lvl = lvl_prev.fold(kr_prev);
        let y_pts: Vec<u32> = f_indices
            .iter()
            .map(|&f_idx| folded_lvl.point(f_idx))
            .collect();
        Ok((y_pts, folded_vals, f_indices.len() + int_h))
    };

    for (r, &(blow, kr, _)) in stages.iter().enumerate() {
        let cl = &cascade_levels[r];
        if cl.lockstep_sc.len() != kr {
            return Err("WHIR lockstep_sc len mismatch".into());
        }
        let log_n = rem_vars + (blow.trailing_zeros() as usize);
        let lvl = CosetLevelExt10::new(log_n);
        stage_levels.push(lvl);

        tr.absorb_nonce32(b"whir_fnonce", &cl.tree_nonce);
        tr.absorb_digest50(b"whir_froot", &cl.root);

        let (prev_shift_pair, z0, z1) = if r >= 1 {
            let (_, kr_prev, t_prev) = stages[r - 1];
            let lvl_prev = &stage_levels[r - 1];
            let prev_n_fib = lvl_prev.n_pts >> kr_prev;
            let cl_prev = &cascade_levels[r - 1];
            let (y_pts, folded_vals, h_cnt, z0, z1) = if r == 1 {
                let (fi, subs) =
                    squeeze_stage0_fibers_and_subs(tr, b"whir_q_s0", prev_n_fib, kr_prev, t_prev);
                let z0 = tr.squeeze_non_base_ext10(b"whir_z0");
                let z1 = tr.squeeze_non_base_ext10(b"whir_z1");
                let mut s0_cols: Vec<usize> = fi
                    .iter()
                    .zip(subs.iter())
                    .map(|(&f, &s)| f + s * prev_n_fib)
                    .collect();
                s0_cols.sort_unstable();
                let (s0_map, s0_h) = verify_s0_cb(&s0_cols, tr)?;
                let (yp, fv, fh) = verify_and_fold_stage_fibers(
                    0,
                    cl_prev,
                    lvl_prev,
                    kr_prev,
                    &stage_alphas[0],
                    &fi,
                    Some((&subs, &s0_map)),
                )?;
                (yp, fv, s0_h + fh, z0, z1)
            } else {
                let fi = tr.squeeze_distinct_indices(b"whir_q_st", prev_n_fib, t_prev);
                let z0 = tr.squeeze_non_base_ext10(b"whir_z0");
                let z1 = tr.squeeze_non_base_ext10(b"whir_z1");
                let (yp, fv, fh) = verify_and_fold_stage_fibers(
                    r - 1,
                    cl_prev,
                    lvl_prev,
                    kr_prev,
                    &stage_alphas[r - 1],
                    &fi,
                    None,
                )?;
                (yp, fv, fh, z0, z1)
            };
            merkle_hashes += h_cnt;
            tr.absorb_ext10_slice(b"whir_f_open", &cl_prev.opened_fibers);
            (Some((y_pts, folded_vals)), z0, z1)
        } else {
            let z0 = tr.squeeze_non_base_ext10(b"whir_z0");
            let z1 = tr.squeeze_non_base_ext10(b"whir_z1");
            (None, z0, z1)
        };

        tr.absorb_ext10(b"whir_o0", cl.ood_evals[0]);
        tr.absorb_ext10(b"whir_o1", cl.ood_evals[1]);

        let tau_shift = if prev_shift_pair.is_some() {
            Some(tr.squeeze_ext10(b"whir_tau_sh", true))
        } else {
            None
        };
        let t0 = tr.squeeze_ext10(b"whir_t0", true);
        let t1 = tr.squeeze_ext10(b"whir_t1", true);

        let a_off = all_alphas.len();
        if let (Some((y_pts, folded_vals)), Some(t_sh)) = (prev_shift_pair, tau_shift) {
            let mut tp = t_sh;
            for &fv in &folded_vals {
                lsc_running = lsc_running.add(tp.mul(fv));
                tp = tp.mul(t_sh);
            }
            shift_records.push((a_off, y_pts, t_sh));
        }
        ood_records.push((a_off, z0, t0, z1, t1));
        lsc_running = lsc_running
            .add(t0.mul(cl.ood_evals[0]))
            .add(t1.mul(cl.ood_evals[1]));

        let mut ar = Vec::with_capacity(kr);
        for (st_i, poly) in cl.lockstep_sc.iter().enumerate() {
            let p0 = poly[0];
            let p1 = poly[0].add(poly[1]).add(poly[2]);
            if p0.add(p1) != lsc_running {
                return Err(format!(
                    "WHIR lockstep sumcheck failed at r={r} step={st_i}"
                ));
            }
            tr.absorb_ext10_slice(b"whir_lsc", poly);
            let alpha = tr.squeeze_ext10(b"whir_alpha", true);
            ar.push(alpha);
            all_alphas.push(alpha);
            lsc_running = eval_poly_ext10(poly, alpha);
        }
        stage_alphas.push(ar);
        rem_vars -= kr;
    }

    tr.absorb_ext10_slice(b"whir_fpoly", final_poly);

    // Check accumulated `lsc_running` against `final_poly` (`len = 128`):
    let mut fin_weights = vec![Ext10::ZERO; w_final];
    let eq_pref = eq_mle_ext10(&zeta[..tot_k], &all_alphas);
    let eq_rem = build_eq_table_lsb_ext10(&zeta[tot_k..]);
    for q in 0..w_final {
        fin_weights[q] = fin_weights[q].add(eq_pref.mul(eq_rem[q]));
    }
    for &(a_off, z0, t0, z1, t1) in &ood_records {
        for (z_ood, tau) in [(z0, t0), (z1, t1)] {
            let mut z_pow = z_ood;
            let mut pref = tau;
            for &ab in &all_alphas[a_off..] {
                pref = pref.mul(Ext10::ONE.sub(ab).add(ab.mul(z_pow)));
                z_pow = z_pow.sq();
            }
            let mut cur = pref;
            for fw in &mut fin_weights {
                *fw = fw.add(cur);
                cur = cur.mul(z_pow);
            }
        }
    }
    for &(a_off, ref y_pts, t_sh) in &shift_records {
        let mut tp = t_sh;
        for &y_bb in y_pts {
            let mut y_pow = y_bb;
            let mut pref = tp;
            for &ab in &all_alphas[a_off..] {
                pref = pref.mul(Ext10::ONE.sub(ab).add(ab.scale_bb(y_pow)));
                y_pow = bmul(y_pow, y_pow);
            }
            let mut cur = pref;
            for fw in &mut fin_weights {
                *fw = fw.add(cur);
                cur = cur.scale_bb(y_pow);
            }
            tp = tp.mul(t_sh);
        }
    }
    let want_lsc = fin_weights
        .iter()
        .zip(final_poly.iter())
        .fold(Ext10::ZERO, |acc, (&w, &f)| acc.add(w.mul(f)));
    if lsc_running != want_lsc {
        return Err("WHIR terminal lockstep check against final_poly failed".into());
    }

    // Verify last cascade stage's shift queries directly against `final_poly`!
    {
        let r_last = stages.len() - 1;
        let (_, kr_last, t_last) = stages[r_last];
        let lvl_last = &stage_levels[r_last];
        let last_n_fib = lvl_last.n_pts >> kr_last;
        let fi = tr.squeeze_distinct_indices(b"whir_q_fin", last_n_fib, t_last);
        let (y_pts, folded_vals, h_fin) = verify_and_fold_stage_fibers(
            r_last,
            &cascade_levels[r_last],
            lvl_last,
            kr_last,
            &stage_alphas[r_last],
            &fi,
            None,
        )?;
        merkle_hashes += h_fin;
        for (&y_bb, &fv) in y_pts.iter().zip(folded_vals.iter()) {
            if fv != eval_poly_ext10_at_bb(final_poly, y_bb) {
                return Err("WHIR final_poly point evaluation mismatch".into());
            }
        }
    }

    Ok(merkle_hashes)
}

// ================================================================================================
// §5. 4-Matrix Joint Stage-0 `Digest400` Online ZK WHIR Batch (`mc = 19`, `blow_0 = 8`)
// ================================================================================================

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct WhirExt10MatrixShape {
    pub mr: usize,
    pub mc: usize,
    pub rd: usize,
    pub usable_rows: usize,
    pub c: usize,
    pub w0: usize,
    pub blow: usize,
    pub n0: usize,
    pub r_total: usize,
    pub subtables: Vec<SubtableMeta>,
}

impl WhirExt10MatrixShape {
    pub fn new_zk_mc19(m_vars_list: &[usize]) -> Self {
        let mut indexed: Vec<(usize, usize)> = m_vars_list.iter().copied().enumerate().collect();
        indexed.sort_by(|a, b| b.1.cmp(&a.1).then_with(|| a.0.cmp(&b.0)));
        let mut offset = 0usize;
        let mut by_orig = vec![
            SubtableMeta {
                id: 0,
                m_vars: 0,
                base_cell: 0,
            };
            m_vars_list.len()
        ];
        for (orig_id, m_v) in indexed {
            assert_eq!(offset & ((1usize << m_v) - 1), 0);
            by_orig[orig_id] = SubtableMeta {
                id: orig_id,
                m_vars: m_v,
                base_cell: offset,
            };
            offset += 1usize << m_v;
        }
        let mc = 19usize;
        let c = 1usize << mc; // 524,288
        let w0 = 2 * c; // 1,048,576 = 2^20
        let blow = ONLINE_WHIR_STAGES[0].0; // 8
        let n0 = blow * w0; // 8,388,608 = 2^23
        let needed_rows = offset.max(64).div_ceil(c);
        let rd = (needed_rows + 4).max(16).next_power_of_two();
        let mr = rd.trailing_zeros() as usize;
        Self {
            mr,
            mc,
            rd,
            usable_rows: rd - 4,
            c,
            w0,
            blow,
            n0,
            r_total: rd + 30, // `10` GMask + `10` Z_gm + `10` P_prox
            subtables: by_orig,
        }
    }

    pub fn tag_bytes(&self) -> Vec<u8> {
        let mut b = Vec::with_capacity(12 + self.subtables.len() * 5);
        b.push(self.mr as u8);
        b.push(self.mc as u8);
        b.push(self.blow as u8);
        b.extend_from_slice(&(self.subtables.len() as u16).to_le_bytes());
        for st in &self.subtables {
            b.push(st.m_vars as u8);
            b.extend_from_slice(&(st.base_cell as u32).to_le_bytes());
        }
        b
    }
}

#[derive(Clone, Debug)]
pub enum LinearTermExt10 {
    PointEval {
        subtable: usize,
        point: Vec<Ext10>,
        weight: Ext10,
    },
    SparseGMaskLimbs {
        limb_subtables: [usize; 10],
        cap: usize,
        offset: usize,
        factor: Ext10,
        weights_lsb: Vec<Ext10>,
    },
}

#[derive(Clone, Debug)]
pub struct JointLinearClaimExt10 {
    pub terms: Vec<LinearTermExt10>,
    pub rhs: Ext10,
}

impl JointLinearClaimExt10 {
    pub fn point_eval(subtable: usize, point: Vec<Ext10>, value: Ext10) -> Self {
        Self {
            terms: vec![LinearTermExt10::PointEval {
                subtable,
                point,
                weight: Ext10::ONE,
            }],
            rhs: value,
        }
    }

    pub fn gmask_sum_claim(
        limb_subtables: [usize; 10],
        w_sum: &SparseGMaskSlice,
        g_sum: Ext10,
    ) -> Self {
        Self {
            terms: vec![LinearTermExt10::SparseGMaskLimbs {
                limb_subtables,
                cap: w_sum.cap,
                offset: w_sum.offset,
                factor: Ext10::ONE,
                weights_lsb: w_sum.weights.clone(),
            }],
            rhs: g_sum,
        }
    }

    pub fn hvzk_terminal_weld(
        mut sec_terms: Vec<LinearTermExt10>,
        limb_subtables: [usize; 10],
        w_at: &SparseGMaskSlice,
        rho: Ext10,
        terminal_masked: Ext10,
    ) -> Self {
        sec_terms.push(LinearTermExt10::SparseGMaskLimbs {
            limb_subtables,
            cap: w_at.cap,
            offset: w_at.offset,
            factor: rho,
            weights_lsb: w_at.weights.clone(),
        });
        Self {
            terms: sec_terms,
            rhs: terminal_masked,
        }
    }
}

#[inline]
pub fn hash_joint_online_s0_col50(
    tree_nonce: &[u8; 32],
    col_idx: usize,
    salt: &[u8; 32],
    col_vals: &[u32],
) -> Digest400 {
    let mut buf = Vec::with_capacity(32 + 4 + 32 + col_vals.len() * 4);
    buf.extend_from_slice(tree_nonce);
    buf.extend_from_slice(&(col_idx as u32).to_le_bytes());
    buf.extend_from_slice(salt);
    for &v in col_vals {
        buf.extend_from_slice(&v.to_le_bytes());
    }
    cshake256_50(ONLINE_S0_LEAF_DOM_50, &buf)
}

pub struct SingleOnlineMatrixData {
    pub shape: WhirExt10MatrixShape,
    pub coeffs: Vec<u32>,
    pub internal_gmask: GMaskExt10,
}

pub struct JointOnlineCommittedBatchExt10 {
    pub matrices: [SingleOnlineMatrixData; 4],
    pub total_rows: usize,
    pub cw0_joint: Vec<u32>, // `[n0 * total_rows]` column-major across all 4 matrices!
    pub col_salts: Vec<[u8; 32]>,
    pub tree_nonce: [u8; 32],
    pub tree0: Vec<Vec<Digest400>>,
    pub root: Digest400,
}

impl JointOnlineCommittedBatchExt10 {
    pub fn commit(shapes: [WhirExt10MatrixShape; 4], tables: [&[&[u32]]; 4]) -> Self {
        let mut rng = CShakeRng::from_seed(b"QW35-24L-JOINT-ONL-RNG-V2", &os_random_seed_32());
        let mut tree_nonce = [0u8; 32];
        rng.fill_bytes(&mut tree_nonce);

        let n0 = shapes[0].n0;
        let w0 = shapes[0].w0;
        for sh in &shapes {
            assert_eq!(sh.n0, n0);
            assert_eq!(sh.w0, w0);
        }

        let mut mat_vec = Vec::with_capacity(4);
        let mut total_rows = 0usize;
        for (sh, tabs) in shapes.into_iter().zip(tables) {
            assert_eq!(tabs.len(), sh.subtables.len());
            let mut coeffs = vec![0u32; sh.r_total * w0];
            for (st, &tab) in sh.subtables.iter().zip(tabs.iter()) {
                assert_eq!(tab.len(), 1usize << st.m_vars);
                for (u, &val) in tab.iter().enumerate() {
                    let cell = st.base_cell + u;
                    let r = cell >> sh.mc;
                    let col = cell & (sh.c - 1);
                    coeffs[r * w0 + col] = if val >= P_U32 { val % P_U32 } else { val };
                }
            }
            for r in 0..sh.usable_rows {
                for col in sh.c..w0 {
                    coeffs[r * w0 + col] = rng.next_bb();
                }
            }
            for r in sh.usable_rows..sh.rd {
                for col in 0..w0 {
                    coeffs[r * w0 + col] = rng.next_bb();
                }
            }
            let m_bits = sh.mc + sh.mr;
            let gm = GMaskExt10::sample(vec![GMaskSpecExt10::new("pcs_sc", m_bits, 2)], &mut rng);
            let n_gm = gm.coeffs.len();
            assert!(n_gm < sh.c);
            for l in 0..10 {
                let r = sh.rd + l;
                for (u, e) in gm.coeffs.iter().enumerate() {
                    coeffs[r * w0 + u] = e.0[l];
                }
                for col in n_gm..w0 {
                    coeffs[r * w0 + col] = rng.next_bb();
                }
            }
            for r in (sh.rd + 10)..sh.r_total {
                for col in 0..w0 {
                    coeffs[r * w0 + col] = rng.next_bb();
                }
            }
            total_rows += sh.r_total;
            mat_vec.push(SingleOnlineMatrixData {
                shape: sh,
                coeffs,
                internal_gmask: gm,
            });
        }
        let matrices: [SingleOnlineMatrixData; 4] = mat_vec.try_into().ok().unwrap();

        let mut col_salts = vec![[0u8; 32]; n0];
        for s in &mut col_salts {
            rng.fill_bytes(s);
        }

        // Memory-lean chunked NTT (`32` rows per batch -> `< 1 GiB` scratch!) directly into `cw0_joint`:
        let log_n0 = n0.trailing_zeros() as usize;
        let shift = canonical_coset_shift_bb_26(log_n0);
        let plan = PackedNttPlanBb::new(n0);
        let mut shift_pows = Vec::with_capacity(w0);
        let mut cur = 1u32;
        for _ in 0..w0 {
            shift_pows.push(cur);
            cur = bmul(cur, shift);
        }

        let mut cw0_joint = vec![0u32; n0 * total_rows];
        let mut global_r_off = 0usize;
        for mat in &matrices {
            let rt = mat.shape.r_total;
            for r_chunk_st in (0..rt).step_by(32) {
                let r_chunk_end = (r_chunk_st + 32).min(rt);
                let chunk_len = r_chunk_end - r_chunk_st;
                let evals: Vec<Vec<u32>> = (r_chunk_st..r_chunk_end)
                    .into_par_iter()
                    .map(|r| {
                        let mut buf = vec![0u32; n0];
                        let src = &mat.coeffs[r * w0..(r + 1) * w0];
                        for k in 0..w0 {
                            buf[k] = bmul(src[k], shift_pows[k]);
                        }
                        plan.forward_in_place(&mut buf);
                        buf
                    })
                    .collect();
                let dst_r_base = global_r_off + r_chunk_st;
                cw0_joint
                    .par_chunks_exact_mut(total_rows * 256)
                    .enumerate()
                    .for_each(|(blk, dst)| {
                        let j0 = blk * 256;
                        for dj in 0..256 {
                            let col_dst = &mut dst[dj * total_rows + dst_r_base
                                ..dj * total_rows + dst_r_base + chunk_len];
                            for dr in 0..chunk_len {
                                col_dst[dr] = evals[dr][j0 + dj];
                            }
                        }
                    });
            }
            global_r_off += rt;
        }

        let leaves: Vec<Digest400> = (0..n0)
            .into_par_iter()
            .map(|j| {
                let col = &cw0_joint[j * total_rows..(j + 1) * total_rows];
                hash_joint_online_s0_col50(&tree_nonce, j, &col_salts[j], col)
            })
            .collect();
        let tree0 = build_merkle_tree50(ONLINE_S0_NODE_DOM_50, &tree_nonce, leaves);
        let root = tree0.last().unwrap()[0];

        Self {
            matrices,
            total_rows,
            cw0_joint,
            col_salts,
            tree_nonce,
            tree0,
            root,
        }
    }
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct WhirMatrixPartProofExt10 {
    pub gmask_sum: Ext10,
    pub z_gm_masks: [Ext10; 2],
    pub row_sc_rounds: Vec<[Ext10; 3]>,
    pub m_eval: Ext10,
    pub u_eval_at_zeta: Ext10,
    pub p_gm_hat_at_zeta: Ext10,
    pub u_prox_at_zeta: Ext10,
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct WhirBatchOpeningProofExt10 {
    pub matrix_parts: Vec<WhirMatrixPartProofExt10>,
    pub shared_coeff_rounds: Vec<[Ext10; 3]>,
    pub s0_joint_col_vals: Vec<u32>,
    pub s0_salts: Vec<[u8; 32]>,
    pub s0_multiproof: MerkleMultiProof50,
    pub cascade_levels: Vec<WhirCascadeLevelProofExt10>,
    pub final_lockstep_sc: Vec<[Ext10; 3]>,
    pub final_poly: Vec<Ext10>,
}

impl WhirBatchOpeningProofExt10 {
    pub fn write_to(&self, out: &mut Vec<u8>) {
        out.push(self.matrix_parts.len() as u8);
        for mp in &self.matrix_parts {
            out.push(mp.row_sc_rounds.len() as u8);
            let mut hdr = Vec::with_capacity(7 + mp.row_sc_rounds.len() * 3);
            hdr.push(mp.gmask_sum);
            hdr.push(mp.z_gm_masks[0]);
            hdr.push(mp.z_gm_masks[1]);
            hdr.push(mp.p_gm_hat_at_zeta);
            hdr.push(mp.m_eval);
            hdr.push(mp.u_eval_at_zeta);
            hdr.push(mp.u_prox_at_zeta);
            for r in &mp.row_sc_rounds {
                hdr.extend_from_slice(r);
            }
            pack_ext10_slice(&hdr, out);
        }
        out.push(self.shared_coeff_rounds.len() as u8);
        let mut csc = Vec::with_capacity(self.shared_coeff_rounds.len() * 3);
        for r in &self.shared_coeff_rounds {
            csc.extend_from_slice(r);
        }
        pack_ext10_slice(&csc, out);

        pack_bb_31b(&self.s0_joint_col_vals, out);
        out.extend_from_slice(&(self.s0_salts.len() as u32).to_le_bytes());
        for s in &self.s0_salts {
            out.extend_from_slice(s);
        }
        self.s0_multiproof.write_to(out);

        out.push(self.cascade_levels.len() as u8);
        for cl in &self.cascade_levels {
            cl.write_to(out);
        }
        out.push(self.final_lockstep_sc.len() as u8);
        let mut fsc = Vec::with_capacity(self.final_lockstep_sc.len() * 3);
        for r in &self.final_lockstep_sc {
            fsc.extend_from_slice(r);
        }
        pack_ext10_slice(&fsc, out);
        pack_ext10_slice(&self.final_poly, out);
    }

    pub fn read_from(cur: &mut ByteCursor<'_>) -> Result<Self, String> {
        let n_m = cur.read_u8()? as usize;
        if n_m != 4 {
            return Err("invalid WHIR matrix_parts count".into());
        }
        let mut matrix_parts = Vec::with_capacity(n_m);
        for _ in 0..n_m {
            let n_sc = cur.read_u8()? as usize;
            if n_sc == 0 || n_sc > 30 {
                return Err("invalid row_sc_rounds count".into());
            }
            let hdr = unpack_ext10_slice(cur, 7 + n_sc * 3)?;
            if hdr.len() != 7 + n_sc * 3 {
                return Err("matrix_parts header len mismatch".into());
            }
            let row_sc_rounds = (0..n_sc)
                .map(|i| [hdr[7 + 3 * i], hdr[7 + 3 * i + 1], hdr[7 + 3 * i + 2]])
                .collect();
            matrix_parts.push(WhirMatrixPartProofExt10 {
                gmask_sum: hdr[0],
                z_gm_masks: [hdr[1], hdr[2]],
                p_gm_hat_at_zeta: hdr[3],
                m_eval: hdr[4],
                u_eval_at_zeta: hdr[5],
                u_prox_at_zeta: hdr[6],
                row_sc_rounds,
            });
        }
        let n_csc = cur.read_u8()? as usize;
        if n_csc == 0 || n_csc > 24 {
            return Err("invalid shared_coeff_rounds count".into());
        }
        let csc_v = unpack_ext10_slice(cur, n_csc * 3)?;
        if csc_v.len() != n_csc * 3 {
            return Err("shared_coeff_rounds len mismatch".into());
        }
        let shared_coeff_rounds = (0..n_csc)
            .map(|i| [csc_v[3 * i], csc_v[3 * i + 1], csc_v[3 * i + 2]])
            .collect();

        let s0_joint_col_vals = unpack_bb_31b(cur, 1 << 20)?;
        let ns = cur.read_u32()? as usize;
        if ns > 1024 {
            return Err("s0_salts overflow".into());
        }
        let mut s0_salts = Vec::with_capacity(ns);
        for _ in 0..ns {
            s0_salts.push(cur.read_arr32()?);
        }
        let s0_multiproof = MerkleMultiProof50::read_from(cur)?;

        let n_cl = cur.read_u8()? as usize;
        if n_cl == 0 || n_cl > 8 {
            return Err("invalid cascade_levels count".into());
        }
        let mut cascade_levels = Vec::with_capacity(n_cl);
        for _ in 0..n_cl {
            cascade_levels.push(WhirCascadeLevelProofExt10::read_from(cur)?);
        }
        let n_fl = cur.read_u8()? as usize;
        if n_fl == 0 || n_fl > 4 {
            return Err("invalid final_lockstep_sc len".into());
        }
        let fsc_v = unpack_ext10_slice(cur, n_fl * 3)?;
        if fsc_v.len() != n_fl * 3 {
            return Err("final_lockstep_sc len mismatch".into());
        }
        let final_lockstep_sc = (0..n_fl)
            .map(|i| [fsc_v[3 * i], fsc_v[3 * i + 1], fsc_v[3 * i + 2]])
            .collect();
        let final_poly = unpack_ext10_slice(cur, 512)?;

        Ok(Self {
            matrix_parts,
            shared_coeff_rounds,
            s0_joint_col_vals,
            s0_salts,
            s0_multiproof,
            cascade_levels,
            final_lockstep_sc,
            final_poly,
        })
    }
}

fn build_internal_gm_weights_ext10(m_bits: usize, r: &[Ext10]) -> (Vec<Ext10>, Vec<Ext10>) {
    let n_u = 3 * m_bits;
    let sc = bpow(2, (m_bits - 1) as u64);
    let two_sc = bmul(2, sc);
    let mut vg = vec![Ext10::ZERO; n_u];
    let mut vat = vec![Ext10::ZERO; n_u];
    for (j, &rj) in r.iter().enumerate() {
        vg[3 * j] = Ext10::from_bb(two_sc);
        vg[3 * j + 1] = Ext10::from_bb(sc);
        vg[3 * j + 2] = Ext10::from_bb(sc);
        vat[3 * j] = Ext10::ONE;
        vat[3 * j + 1] = rj;
        vat[3 * j + 2] = rj.sq();
    }
    (vg, vat)
}

fn combine_rows_bb_ext10(coeffs: &[u32], w0: usize, row_weights: &[Ext10]) -> Vec<Ext10> {
    let mut out = vec![Ext10::ZERO; w0];
    let active: Vec<(usize, Ext10)> = row_weights
        .iter()
        .copied()
        .enumerate()
        .filter(|&(_, rw)| !rw.is_zero())
        .collect();
    out.par_chunks_mut(512).enumerate().for_each(|(blk, dst)| {
        let base_c = blk * 512;
        let mut acc = vec![[0u128; 10]; dst.len()];
        for &(r, rw) in &active {
            let sl = &coeffs[r * w0 + base_c..r * w0 + base_c + dst.len()];
            let w = rw.0;
            for (dc, &v) in sl.iter().enumerate() {
                if v != 0 {
                    let vv = v as u128;
                    for l in 0..10 {
                        acc[dc][l] += vv * (w[l] as u128);
                    }
                }
            }
        }
        for (dc, slot) in dst.iter_mut().enumerate() {
            *slot = Ext10(std::array::from_fn(|l| reduce_u128_bb(acc[dc][l])));
        }
    });
    out
}

fn pack_10_rows_ext10(coeffs: &[u32], w0: usize, r_start: usize) -> Vec<Ext10> {
    (0..w0)
        .map(|c| Ext10(std::array::from_fn(|l| coeffs[(r_start + l) * w0 + c])))
        .collect()
}

pub fn open_online_whir_batch_24l(
    batch: &JointOnlineCommittedBatchExt10,
    claims: [&[JointLinearClaimExt10]; 4],
    tr: &mut Ext10Transcript,
) -> WhirBatchOpeningProofExt10 {
    let w_max = batch.matrices[0].shape.w0;
    let w_max_bits = w_max.trailing_zeros() as usize;

    tr.absorb_nonce32(b"onl_jnonce", &batch.tree_nonce);
    tr.absorb_digest50(b"onl_jroot", &batch.root);
    let mut gmask_sums = [Ext10::ZERO; 4];
    for m_idx in 0..4 {
        let mat = &batch.matrices[m_idx];
        tr.absorb_u32(b"whir_m_idx", m_idx as u32);
        tr.absorb_bytes(b"whir_m_shape", &mat.shape.tag_bytes());
        tr.absorb_u32(b"whir_m_ncl", claims[m_idx].len() as u32);
        for cl in claims[m_idx] {
            tr.absorb_ext10(b"whir_cl_rhs", cl.rhs);
        }
        let gs = mat.internal_gmask.hypercube_sum("pcs_sc");
        gmask_sums[m_idx] = gs;
        tr.absorb_ext10(b"whir_gm_sum", gs);
    }

    // Lockstep Round 1: squeeze all 4 `beta`s + all 4 `rho`s!
    let betas = tr.squeeze_ext10_vec(b"whir_cl_betas", 4, true);
    let rhos = tr.squeeze_ext10_vec(b"whir_gm_rhos", 4, true);

    struct RowScState {
        a_tbl: Vec<Ext10>,
        m_tbl: Vec<Ext10>,
        m_bits: usize,
        rounds: Vec<[Ext10; 3]>,
        z_challenges: Vec<Ext10>,
    }

    let mut rstates: Vec<RowScState> = (0..4)
        .into_par_iter()
        .map(|m_idx| {
            let mat = &batch.matrices[m_idx];
            let sh = &mat.shape;
            let total_cells = sh.rd * sh.c;
            let mut a_tbl = vec![Ext10::ZERO; total_cells];
            let mut b_pw = Ext10::ONE;
            for cl in claims[m_idx] {
                for term in &cl.terms {
                    match term {
                        LinearTermExt10::PointEval {
                            subtable,
                            point,
                            weight,
                        } => {
                            let st = sh.subtables[*subtable];
                            let eq_pt = build_eq_table_lsb_ext10(point);
                            let scale = b_pw.mul(*weight);
                            let dst = &mut a_tbl[st.base_cell..st.base_cell + eq_pt.len()];
                            for (d, &e) in dst.iter_mut().zip(eq_pt.iter()) {
                                *d = d.add(scale.mul(e));
                            }
                        }
                        LinearTermExt10::SparseGMaskLimbs {
                            limb_subtables,
                            cap: _,
                            offset,
                            factor,
                            weights_lsb,
                        } => {
                            let base_f = b_pw.mul(*factor);
                            for (l, &sub_l) in limb_subtables.iter().enumerate() {
                                let fl = base_f.mul(Ext10::basis(l));
                                let st = sh.subtables[sub_l];
                                let start = st.base_cell + *offset;
                                let dst = &mut a_tbl[start..start + weights_lsb.len()];
                                for (d, &w) in dst.iter_mut().zip(weights_lsb.iter()) {
                                    *d = d.add(fl.mul(w));
                                }
                            }
                        }
                    }
                }
                b_pw = b_pw.mul(betas[m_idx]);
            }
            let m_bits = sh.mc + sh.mr;
            RowScState {
                a_tbl,
                m_tbl: Vec::new(),
                m_bits,
                rounds: Vec::with_capacity(m_bits),
                z_challenges: Vec::with_capacity(m_bits),
            }
        })
        .collect();

    let max_m_bits = rstates.iter().map(|s| s.m_bits).max().unwrap();
    for rd_i in 0..max_m_bits {
        let polys: Vec<Option<[Ext10; 3]>> = (0..4)
            .into_par_iter()
            .map(|m_idx| {
                let st = &rstates[m_idx];
                if rd_i >= st.m_bits {
                    return None;
                }
                let mat = &batch.matrices[m_idx];
                let sh = &mat.shape;
                let unm = if rd_i == 0 {
                    let half0 = (sh.rd * sh.c) / 2;
                    (0..half0)
                        .into_par_iter()
                        .map(|u| {
                            let idx0 = 2 * u;
                            let r = idx0 >> sh.mc;
                            let c0 = idx0 & (sh.c - 1);
                            let m0 = mat.coeffs[r * sh.w0 + c0];
                            let m1 = mat.coeffs[r * sh.w0 + c0 + 1];
                            let dm = bsub(m1, m0);
                            let (a0, a1) = (st.a_tbl[idx0], st.a_tbl[idx0 + 1]);
                            let da = a1.sub(a0);
                            [
                                a0.scale_bb(m0),
                                a0.scale_bb(dm).add(da.scale_bb(m0)),
                                da.scale_bb(dm),
                            ]
                        })
                        .reduce(
                            || [Ext10::ZERO; 3],
                            |a, b| [a[0].add(b[0]), a[1].add(b[1]), a[2].add(b[2])],
                        )
                } else {
                    let half = st.a_tbl.len() / 2;
                    let eval_p = |u: usize| -> [Ext10; 3] {
                        let (a0, a1) = (st.a_tbl[2 * u], st.a_tbl[2 * u + 1]);
                        let (m0, m1) = (st.m_tbl[2 * u], st.m_tbl[2 * u + 1]);
                        let da = a1.sub(a0);
                        let dm = m1.sub(m0);
                        [a0.mul(m0), a0.mul(dm).add(da.mul(m0)), da.mul(dm)]
                    };
                    if half >= 2048 {
                        (0..half).into_par_iter().map(eval_p).reduce(
                            || [Ext10::ZERO; 3],
                            |a, b| [a[0].add(b[0]), a[1].add(b[1]), a[2].add(b[2])],
                        )
                    } else {
                        let mut acc = [Ext10::ZERO; 3];
                        for u in 0..half {
                            let x = eval_p(u);
                            for k in 0..3 {
                                acc[k] = acc[k].add(x[k]);
                            }
                        }
                        acc
                    }
                };
                let bv = mat.internal_gmask.blind_round_poly(
                    "pcs_sc",
                    rd_i,
                    &st.z_challenges,
                    rhos[m_idx],
                    &unm,
                );
                Some([bv[0], bv[1], bv[2]])
            })
            .collect();

        let mut flat = Vec::with_capacity(12);
        let mut active = Vec::with_capacity(4);
        for (m_idx, opt_p) in polys.iter().enumerate() {
            if let Some(p) = opt_p {
                flat.extend_from_slice(p);
                active.push(m_idx);
            }
        }
        tr.absorb_ext10_slice(b"whir_rsc_batch", &flat);
        let mut r_chals = Vec::with_capacity(active.len());
        for (k, _) in active.iter().enumerate() {
            let lbl = format!("whir_rz_{k}");
            r_chals.push(tr.squeeze_non_binary_ext10(lbl.as_bytes()));
        }

        let mut ch_by_m = [None; 4];
        for (&m_idx, &ch) in active.iter().zip(r_chals.iter()) {
            ch_by_m[m_idx] = Some(ch);
        }

        rstates.par_iter_mut().enumerate().for_each(|(m_idx, st)| {
            if let Some(ri) = ch_by_m[m_idx] {
                st.rounds.push(polys[m_idx].unwrap());
                st.z_challenges.push(ri);
                let mat = &batch.matrices[m_idx];
                let sh = &mat.shape;
                if rd_i == 0 {
                    let half0 = (sh.rd * sh.c) / 2;
                    st.m_tbl = (0..half0)
                        .into_par_iter()
                        .map(|u| {
                            let idx0 = 2 * u;
                            let r = idx0 >> sh.mc;
                            let c0 = idx0 & (sh.c - 1);
                            let m0 = mat.coeffs[r * sh.w0 + c0];
                            let m1 = mat.coeffs[r * sh.w0 + c0 + 1];
                            Ext10::from_bb(m0).add(ri.scale_bb(bsub(m1, m0)))
                        })
                        .collect();
                    st.a_tbl = (0..half0)
                        .into_par_iter()
                        .map(|u| {
                            st.a_tbl[2 * u].add(ri.mul(st.a_tbl[2 * u + 1].sub(st.a_tbl[2 * u])))
                        })
                        .collect();
                } else {
                    let half = st.a_tbl.len() / 2;
                    if half >= 4096 {
                        st.a_tbl = (0..half)
                            .into_par_iter()
                            .map(|u| {
                                st.a_tbl[2 * u]
                                    .add(ri.mul(st.a_tbl[2 * u + 1].sub(st.a_tbl[2 * u])))
                            })
                            .collect();
                        st.m_tbl = (0..half)
                            .into_par_iter()
                            .map(|u| {
                                st.m_tbl[2 * u]
                                    .add(ri.mul(st.m_tbl[2 * u + 1].sub(st.m_tbl[2 * u])))
                            })
                            .collect();
                    } else {
                        st.a_tbl = fold_ext10(&st.a_tbl, ri);
                        st.m_tbl = fold_ext10(&st.m_tbl, ri);
                    }
                }
            }
        });
    }

    // Compute `m_eval`, `u_eval`, `(sg, sat)` across all 4 matrices -> absorb in 1 batch -> squeeze `bgm`s & `lam`s!
    let mut m_evals = [Ext10::ZERO; 4];
    let mut u_evals: Vec<Vec<Ext10>> = Vec::with_capacity(4);
    let mut p_gms: Vec<Vec<Ext10>> = Vec::with_capacity(4);
    let mut z_gms: Vec<Vec<Ext10>> = Vec::with_capacity(4);
    let mut vgs: Vec<Vec<Ext10>> = Vec::with_capacity(4);
    let mut vats: Vec<Vec<Ext10>> = Vec::with_capacity(4);
    let mut z_gm_masks = [[Ext10::ZERO; 2]; 4];

    for m_idx in 0..4 {
        let mat = &batch.matrices[m_idx];
        let sh = &mat.shape;
        let st = &rstates[m_idx];
        m_evals[m_idx] = st.m_tbl[0];
        let eq_row = build_eq_table_lsb_ext10(&st.z_challenges[sh.mc..]);
        u_evals.push(combine_rows_bb_ext10(&mat.coeffs, sh.w0, &eq_row));

        let p_gm = pack_10_rows_ext10(&mat.coeffs, sh.w0, sh.rd);
        let z_gm = pack_10_rows_ext10(&mat.coeffs, sh.w0, sh.rd + 10);
        let (vg, vat) = build_internal_gm_weights_ext10(st.m_bits, &st.z_challenges);
        let mut sg = Ext10::ZERO;
        let mut sat = Ext10::ZERO;
        for u in 0..vg.len() {
            sg = sg.add(vg[u].mul(z_gm[u]));
            sat = sat.add(vat[u].mul(z_gm[u]));
        }
        z_gm_masks[m_idx] = [sg, sat];
        p_gms.push(p_gm);
        z_gms.push(z_gm);
        vgs.push(vg);
        vats.push(vat);
    }

    for m_idx in 0..4 {
        tr.absorb_ext10(b"whir_meval", m_evals[m_idx]);
        tr.absorb_ext10(b"whir_sg", z_gm_masks[m_idx][0]);
        tr.absorb_ext10(b"whir_sat", z_gm_masks[m_idx][1]);
    }
    let bgms = tr.squeeze_ext10_vec(b"whir_bgms", 4, true);
    let lam_evs_tail = tr.squeeze_ext10_vec(b"whir_lam_evs", 3, true);
    let lam_gms = tr.squeeze_ext10_vec(b"whir_lam_gms", 8, true);
    let lam_evs = [
        Ext10::ONE,
        lam_evs_tail[0],
        lam_evs_tail[1],
        lam_evs_tail[2],
    ];

    let p_gm_hats: Vec<Vec<Ext10>> = (0..4)
        .map(|m_idx| {
            let bgm = bgms[m_idx];
            p_gms[m_idx]
                .iter()
                .zip(z_gms[m_idx].iter())
                .map(|(&p, &z)| p.add(bgm.mul(z)))
                .collect()
        })
        .collect();

    struct LiftedPair {
        v: Vec<Ext10>,
        p: Vec<Ext10>,
    }
    let mut pairs = Vec::with_capacity(8);
    for m_idx in 0..4 {
        let sh = &batch.matrices[m_idx].shape;
        let eq_col = build_eq_table_lsb_ext10(&rstates[m_idx].z_challenges[..sh.mc]);
        let mut ve = vec![Ext10::ZERO; w_max];
        for u in 0..sh.c {
            ve[u] = lam_evs[m_idx].mul(eq_col[u]);
        }
        pairs.push(LiftedPair {
            v: ve,
            p: u_evals[m_idx].clone(),
        });

        let (l0, l1) = (lam_gms[2 * m_idx], lam_gms[2 * m_idx + 1]);
        let mut vgm = vec![Ext10::ZERO; w_max];
        for u in 0..vgs[m_idx].len() {
            vgm[u] = l0.mul(vgs[m_idx][u]).add(l1.mul(vats[m_idx][u]));
        }
        pairs.push(LiftedPair {
            v: vgm,
            p: p_gm_hats[m_idx].clone(),
        });
    }

    let mut shared_coeff_rounds = Vec::with_capacity(w_max_bits);
    let mut zeta = Vec::with_capacity(w_max_bits);
    let mut len_c = w_max;
    for _ in 0..w_max_bits {
        let half = len_c / 2;
        let eval_c = |u: usize| -> [Ext10; 3] {
            let (mut c0, mut c1, mut c2) = (Ext10::ZERO, Ext10::ZERO, Ext10::ZERO);
            for lp in &pairs {
                let (v0, v1) = (lp.v[2 * u], lp.v[2 * u + 1]);
                let (p0, p1) = (lp.p[2 * u], lp.p[2 * u + 1]);
                if v0.is_zero() && v1.is_zero() {
                    continue;
                }
                let dv = v1.sub(v0);
                let dp = p1.sub(p0);
                c0 = c0.add(v0.mul(p0));
                c1 = c1.add(v0.mul(dp).add(dv.mul(p0)));
                c2 = c2.add(dv.mul(dp));
            }
            [c0, c1, c2]
        };
        let poly = if half >= 2048 {
            (0..half).into_par_iter().map(eval_c).reduce(
                || [Ext10::ZERO; 3],
                |a, b| [a[0].add(b[0]), a[1].add(b[1]), a[2].add(b[2])],
            )
        } else {
            let mut acc = [Ext10::ZERO; 3];
            for u in 0..half {
                let x = eval_c(u);
                for k in 0..3 {
                    acc[k] = acc[k].add(x[k]);
                }
            }
            acc
        };
        tr.absorb_ext10_slice(b"whir_csc", &poly);
        let z_i = tr.squeeze_ext10(b"whir_cz", true);
        shared_coeff_rounds.push(poly);
        zeta.push(z_i);

        for lp in &mut pairs {
            if half >= 4096 {
                lp.v = (0..half)
                    .into_par_iter()
                    .map(|u| lp.v[2 * u].add(z_i.mul(lp.v[2 * u + 1].sub(lp.v[2 * u]))))
                    .collect();
                lp.p = (0..half)
                    .into_par_iter()
                    .map(|u| lp.p[2 * u].add(z_i.mul(lp.p[2 * u + 1].sub(lp.p[2 * u]))))
                    .collect();
            } else {
                lp.v = fold_ext10(&lp.v, z_i);
                lp.p = fold_ext10(&lp.p, z_i);
            }
        }
        len_c = half;
    }

    let eq_zeta = build_eq_table_lsb_ext10(&zeta);
    let eval_at_zeta = |tbl: &[Ext10]| -> Ext10 {
        tbl.par_iter()
            .zip(eq_zeta.par_iter())
            .map(|(&t, &e)| t.mul(e))
            .reduce(|| Ext10::ZERO, |a, b| a.add(b))
    };

    let mut u_ev_zetas = [Ext10::ZERO; 4];
    let mut p_gm_zetas = [Ext10::ZERO; 4];
    for m_idx in 0..4 {
        u_ev_zetas[m_idx] = eval_at_zeta(&u_evals[m_idx]);
        p_gm_zetas[m_idx] = eval_at_zeta(&p_gm_hats[m_idx]);
        tr.absorb_ext10(b"whir_uez", u_ev_zetas[m_idx]);
        tr.absorb_ext10(b"whir_pgz", p_gm_zetas[m_idx]);
    }

    // Uniform linear `d = 1` proximity weights (`[DKT26]` Thm 5.10/5.12 with `d = 1`!):
    let mut u_proxs = Vec::with_capacity(4);
    let mut u_prox_zetas = [Ext10::ZERO; 4];
    let mut gammas_per_m = Vec::with_capacity(4);
    for m_idx in 0..4 {
        let sh = &batch.matrices[m_idx].shape;
        let non_prox = sh.rd + 20;
        let lbl = format!("whir_gam_{m_idx}");
        gammas_per_m.push(tr.squeeze_ext10_vec(lbl.as_bytes(), non_prox, true));
    }
    for m_idx in 0..4 {
        let mat = &batch.matrices[m_idx];
        let sh = &mat.shape;
        let mut pw = gammas_per_m[m_idx].clone();
        for l in 0..10 {
            pw.push(Ext10::basis(l));
        }
        let upr = combine_rows_bb_ext10(&mat.coeffs, sh.w0, &pw);
        u_prox_zetas[m_idx] = eval_at_zeta(&upr);
        tr.absorb_ext10(b"whir_uprz", u_prox_zetas[m_idx]);
        u_proxs.push(upr);
    }

    let mus_tail = tr.squeeze_ext10_vec(b"whir_mus", 3, true);
    let th_evs = tr.squeeze_ext10_vec(b"whir_th_evs", 4, true);
    let th_gms = tr.squeeze_ext10_vec(b"whir_th_gms", 4, true);
    let mus = [Ext10::ONE, mus_tail[0], mus_tail[1], mus_tail[2]];

    let mut f_joint = vec![Ext10::ZERO; w_max];
    for m_idx in 0..4 {
        let mu = mus[m_idx];
        let tev = th_evs[m_idx];
        let tgm = th_gms[m_idx];
        for u in 0..w_max {
            let fm_u = u_proxs[m_idx][u]
                .add(tev.mul(u_evals[m_idx][u]))
                .add(tgm.mul(p_gm_hats[m_idx][u]));
            f_joint[u] = f_joint[u].add(mu.mul(fm_u));
        }
    }

    let mut s0_joint_col_vals = Vec::new();
    let mut s0_salts = Vec::new();
    let mut s0_multiproof = MerkleMultiProof50 {
        aux_hashes: Vec::new(),
    };

    let (cascade_levels, final_poly) = prove_progressive_whir_cascade(
        f_joint,
        &zeta,
        &ONLINE_WHIR_STAGES,
        ProgressiveCascadeDomains {
            leaf_dom: ONLINE_FOLD_LEAF_DOM_50,
            node_dom: ONLINE_FOLD_NODE_DOM_50,
        },
        false,
        |s0_cols, tr_cb| {
            let tr_tot = batch.total_rows;
            s0_joint_col_vals = Vec::with_capacity(s0_cols.len() * tr_tot);
            s0_salts = Vec::with_capacity(s0_cols.len());
            for &c_idx in s0_cols {
                s0_joint_col_vals
                    .extend_from_slice(&batch.cw0_joint[c_idx * tr_tot..(c_idx + 1) * tr_tot]);
                s0_salts.push(batch.col_salts[c_idx]);
            }
            s0_multiproof = MerkleMultiProof50::build(&batch.tree0, s0_cols);
            let mut raw = Vec::with_capacity(s0_cols.len() * 32);
            for s in &s0_salts {
                raw.extend_from_slice(s);
            }
            tr_cb.absorb_bytes(b"onl_s0_salts", &raw);
            let mut pk = Vec::new();
            pack_bb_31b(&s0_joint_col_vals, &mut pk);
            tr_cb.absorb_bytes(b"onl_s0_cols", &pk);
        },
        tr,
    );

    let matrix_parts = rstates
        .into_iter()
        .enumerate()
        .map(|(m_idx, st)| WhirMatrixPartProofExt10 {
            gmask_sum: gmask_sums[m_idx],
            z_gm_masks: z_gm_masks[m_idx],
            row_sc_rounds: st.rounds,
            m_eval: m_evals[m_idx],
            u_eval_at_zeta: u_ev_zetas[m_idx],
            p_gm_hat_at_zeta: p_gm_zetas[m_idx],
            u_prox_at_zeta: u_prox_zetas[m_idx],
        })
        .collect();

    WhirBatchOpeningProofExt10 {
        matrix_parts,
        shared_coeff_rounds,
        s0_joint_col_vals,
        s0_salts,
        s0_multiproof,
        cascade_levels,
        final_lockstep_sc: vec![[Ext10::ZERO; 3]],
        final_poly,
    }
}

pub fn verify_online_whir_batch_24l(
    joint_nonce: &[u8; 32],
    joint_root: &Digest400,
    shapes: &[WhirExt10MatrixShape; 4],
    claims: [&[JointLinearClaimExt10]; 4],
    prf: &WhirBatchOpeningProofExt10,
    tr: &mut Ext10Transcript,
) -> Result<usize, String> {
    if prf.matrix_parts.len() != 4 {
        return Err("WHIR batch matrix_parts count mismatch".into());
    }
    let w_max = shapes[0].w0;
    let w_max_bits = w_max.trailing_zeros() as usize;
    if prf.shared_coeff_rounds.len() != w_max_bits {
        return Err("WHIR shared_coeff_rounds length mismatch".into());
    }
    for (mp, sh) in prf.matrix_parts.iter().zip(shapes.iter()) {
        if mp.row_sc_rounds.len() != sh.mc + sh.mr {
            return Err("WHIR matrix part round mismatch".into());
        }
    }

    tr.absorb_nonce32(b"onl_jnonce", joint_nonce);
    tr.absorb_digest50(b"onl_jroot", joint_root);
    for m_idx in 0..4 {
        tr.absorb_u32(b"whir_m_idx", m_idx as u32);
        tr.absorb_bytes(b"whir_m_shape", &shapes[m_idx].tag_bytes());
        tr.absorb_u32(b"whir_m_ncl", claims[m_idx].len() as u32);
        for cl in claims[m_idx] {
            tr.absorb_ext10(b"whir_cl_rhs", cl.rhs);
        }
        tr.absorb_ext10(b"whir_gm_sum", prf.matrix_parts[m_idx].gmask_sum);
    }

    let betas = tr.squeeze_ext10_vec(b"whir_cl_betas", 4, true);
    let rhos = tr.squeeze_ext10_vec(b"whir_gm_rhos", 4, true);

    let mut beta_pows: [Vec<Ext10>; 4] = [Vec::new(), Vec::new(), Vec::new(), Vec::new()];
    let mut running = [Ext10::ZERO; 4];
    let mut z_chals: [Vec<Ext10>; 4] = [Vec::new(), Vec::new(), Vec::new(), Vec::new()];
    for m_idx in 0..4 {
        let mut y_batch = Ext10::ZERO;
        let mut b_pw = Ext10::ONE;
        for cl in claims[m_idx] {
            y_batch = y_batch.add(b_pw.mul(cl.rhs));
            beta_pows[m_idx].push(b_pw);
            b_pw = b_pw.mul(betas[m_idx]);
        }
        running[m_idx] = y_batch.add(rhos[m_idx].mul(prf.matrix_parts[m_idx].gmask_sum));
        z_chals[m_idx] = Vec::with_capacity(shapes[m_idx].mc + shapes[m_idx].mr);
    }

    let max_m_bits = shapes.iter().map(|s| s.mc + s.mr).max().unwrap();
    for rd_i in 0..max_m_bits {
        let mut flat = Vec::with_capacity(12);
        let mut active = Vec::with_capacity(4);
        for m_idx in 0..4 {
            let m_bits = shapes[m_idx].mc + shapes[m_idx].mr;
            if rd_i < m_bits {
                let poly = &prf.matrix_parts[m_idx].row_sc_rounds[rd_i];
                let p0 = poly[0];
                let p1 = poly[0].add(poly[1]).add(poly[2]);
                if p0.add(p1) != running[m_idx] {
                    return Err(format!(
                        "WHIR matrix {m_idx} row sumcheck round {rd_i} failed"
                    ));
                }
                flat.extend_from_slice(poly);
                active.push(m_idx);
            }
        }
        tr.absorb_ext10_slice(b"whir_rsc_batch", &flat);
        for (k, &m_idx) in active.iter().enumerate() {
            let lbl = format!("whir_rz_{k}");
            let ri = tr.squeeze_non_binary_ext10(lbl.as_bytes());
            let poly = &prf.matrix_parts[m_idx].row_sc_rounds[rd_i];
            running[m_idx] = eval_poly_ext10(poly, ri);
            z_chals[m_idx].push(ri);
        }
    }

    let ygs_res: Result<Vec<Ext10>, String> = (0..4)
        .into_par_iter()
        .map(|m_idx| {
            let sh = &shapes[m_idx];
            let m_bits = sh.mc + sh.mr;
            let zc = &z_chals[m_idx];
            let has_gmask_terms = claims[m_idx].iter().any(|cl| {
                cl.terms
                    .iter()
                    .any(|t| matches!(t, LinearTermExt10::SparseGMaskLimbs { .. }))
            });
            let cached_eq12 = if has_gmask_terms && m_bits >= 12 {
                Some(build_eq_table_lsb_ext10(&zc[..12]))
            } else {
                None
            };
            let claim_contribs: Result<Vec<Ext10>, String> = claims[m_idx]
                .par_iter()
                .enumerate()
                .map(|(q_idx, cl)| {
                    let mut cl_ev = Ext10::ZERO;
                    for term in &cl.terms {
                        match term {
                            LinearTermExt10::PointEval {
                                subtable,
                                point,
                                weight,
                            } => {
                                if *subtable >= sh.subtables.len() {
                                    return Err("subtable OOB".into());
                                }
                                let st = sh.subtables[*subtable];
                                if point.len() != st.m_vars {
                                    return Err("PointEval dim mismatch".into());
                                }
                                let prefix = st.base_cell >> st.m_vars;
                                let mut p_ev = *weight;
                                for (b, &pt_b) in point.iter().enumerate() {
                                    p_ev = p_ev.mul(eq_lin_ext10(pt_b, zc[b]));
                                }
                                for (b, &zb) in zc.iter().enumerate().take(m_bits).skip(st.m_vars) {
                                    let bit = (prefix >> (b - st.m_vars)) & 1;
                                    p_ev = p_ev.mul(if bit == 1 { zb } else { Ext10::ONE.sub(zb) });
                                }
                                cl_ev = cl_ev.add(p_ev);
                            }
                            LinearTermExt10::SparseGMaskLimbs {
                                limb_subtables,
                                cap,
                                offset,
                                factor,
                                weights_lsb,
                            } => {
                                let st0 = *limb_subtables
                                    .first()
                                    .filter(|&&s| s < sh.subtables.len())
                                    .ok_or_else(|| "subtable OOB".to_string())?;
                                let mv = sh.subtables[st0].m_vars;
                                if *cap != (1usize << mv)
                                    || offset.saturating_add(weights_lsb.len()) > *cap
                                {
                                    return Err("SparseGMaskLimbs bounds mismatch".into());
                                }
                                let eq_ref = cached_eq12
                                    .as_deref()
                                    .filter(|e| e.len() == *cap)
                                    .map(std::borrow::Cow::Borrowed)
                                    .unwrap_or_else(|| {
                                        std::borrow::Cow::Owned(build_eq_table_lsb_ext10(&zc[..mv]))
                                    });
                                let mut lo_dot = Ext10::ZERO;
                                for (w, e) in weights_lsb
                                    .iter()
                                    .zip(eq_ref[*offset..*offset + weights_lsb.len()].iter())
                                {
                                    lo_dot = lo_dot.add(w.mul(*e));
                                }
                                let mut limb_sum = Ext10::ZERO;
                                for (l, &sub_l) in limb_subtables.iter().enumerate() {
                                    if sub_l >= sh.subtables.len()
                                        || sh.subtables[sub_l].m_vars != mv
                                    {
                                        return Err(
                                            "SparseGMaskLimbs limb subtable mismatch".into()
                                        );
                                    }
                                    let pref = sh.subtables[sub_l].base_cell >> mv;
                                    let mut p_ev = Ext10::basis(l);
                                    for (b, &zb) in zc.iter().enumerate().take(m_bits).skip(mv) {
                                        let bit = (pref >> (b - mv)) & 1;
                                        p_ev = p_ev.mul(if bit == 1 {
                                            zb
                                        } else {
                                            Ext10::ONE.sub(zb)
                                        });
                                    }
                                    limb_sum = limb_sum.add(p_ev);
                                }
                                cl_ev = cl_ev.add(factor.mul(limb_sum).mul(lo_dot));
                            }
                        }
                    }
                    Ok(beta_pows[m_idx][q_idx].mul(cl_ev))
                })
                .collect();
            let a_eval = claim_contribs?
                .into_iter()
                .fold(Ext10::ZERO, |acc, v| acc.add(v));
            let mp = &prf.matrix_parts[m_idx];
            let rho_inv = rhos[m_idx].inv().ok_or_else(|| "zero rho".to_string())?;
            Ok(running[m_idx].sub(a_eval.mul(mp.m_eval)).mul(rho_inv))
        })
        .collect();
    let ygs_vec = ygs_res?;
    let mut ygs = [Ext10::ZERO; 4];
    for m_idx in 0..4 {
        ygs[m_idx] = ygs_vec[m_idx];
        let mp = &prf.matrix_parts[m_idx];
        tr.absorb_ext10(b"whir_meval", mp.m_eval);
        tr.absorb_ext10(b"whir_sg", mp.z_gm_masks[0]);
        tr.absorb_ext10(b"whir_sat", mp.z_gm_masks[1]);
    }

    let bgms = tr.squeeze_ext10_vec(b"whir_bgms", 4, true);
    let lam_evs_tail = tr.squeeze_ext10_vec(b"whir_lam_evs", 3, true);
    let lam_gms = tr.squeeze_ext10_vec(b"whir_lam_gms", 8, true);
    let lam_evs = [
        Ext10::ONE,
        lam_evs_tail[0],
        lam_evs_tail[1],
        lam_evs_tail[2],
    ];

    let mut csc_running = Ext10::ZERO;
    for m_idx in 0..4 {
        let mp = &prf.matrix_parts[m_idx];
        let g_hat = mp.gmask_sum.add(bgms[m_idx].mul(mp.z_gm_masks[0]));
        let yg_hat = ygs[m_idx].add(bgms[m_idx].mul(mp.z_gm_masks[1]));
        let (l0, l1) = (lam_gms[2 * m_idx], lam_gms[2 * m_idx + 1]);
        csc_running = csc_running
            .add(lam_evs[m_idx].mul(mp.m_eval))
            .add(l0.mul(g_hat))
            .add(l1.mul(yg_hat));
    }

    let mut zeta = Vec::with_capacity(w_max_bits);
    for (r_idx, poly) in prf.shared_coeff_rounds.iter().enumerate() {
        let p0 = poly[0];
        let p1 = poly[0].add(poly[1]).add(poly[2]);
        if p0.add(p1) != csc_running {
            return Err(format!("WHIR shared coeff sumcheck round {r_idx} failed"));
        }
        tr.absorb_ext10_slice(b"whir_csc", poly);
        let z_i = tr.squeeze_ext10(b"whir_cz", true);
        zeta.push(z_i);
        csc_running = eval_poly_ext10(poly, z_i);
    }

    let mut want_csc = Ext10::ZERO;
    for m_idx in 0..4 {
        let sh = &shapes[m_idx];
        let mp = &prf.matrix_parts[m_idx];
        let mut ve_hi = lam_evs[m_idx];
        for (b, &zc) in z_chals[m_idx][..sh.mc].iter().enumerate() {
            ve_hi = ve_hi.mul(eq_lin_ext10(zc, zeta[b]));
        }
        ve_hi = ve_hi.mul(Ext10::ONE.sub(zeta[sh.mc]));
        want_csc = want_csc.add(ve_hi.mul(mp.u_eval_at_zeta));

        let (l0, l1) = (lam_gms[2 * m_idx], lam_gms[2 * m_idx + 1]);
        let m_bits = sh.mc + sh.mr;
        let (vg, vat) = build_internal_gm_weights_ext10(m_bits, &z_chals[m_idx]);
        let k_gm = (vg.len().saturating_sub(1).max(1) as u64).ilog2() as usize + 1;
        let eq_gm_lo = build_eq_table_lsb_ext10(&zeta[..k_gm]);
        let mut zero_gm_hi = Ext10::ONE;
        for &zt in &zeta[k_gm..] {
            zero_gm_hi = zero_gm_hi.mul(Ext10::ONE.sub(zt));
        }
        let mut vgm_lo = Ext10::ZERO;
        for u in 0..vg.len() {
            vgm_lo = vgm_lo.add(l0.mul(vg[u]).add(l1.mul(vat[u])).mul(eq_gm_lo[u]));
        }
        want_csc = want_csc.add(vgm_lo.mul(zero_gm_hi).mul(mp.p_gm_hat_at_zeta));
    }
    if csc_running != want_csc {
        return Err("WHIR shared coeff sumcheck terminal check failed".into());
    }

    for mp in &prf.matrix_parts {
        tr.absorb_ext10(b"whir_uez", mp.u_eval_at_zeta);
        tr.absorb_ext10(b"whir_pgz", mp.p_gm_hat_at_zeta);
    }

    let mut gammas_per_m = Vec::with_capacity(4);
    for (m_idx, sh) in shapes.iter().enumerate() {
        let non_prox = sh.rd + 20;
        let lbl = format!("whir_gam_{m_idx}");
        gammas_per_m.push(tr.squeeze_ext10_vec(lbl.as_bytes(), non_prox, true));
    }
    for mp in &prf.matrix_parts {
        tr.absorb_ext10(b"whir_uprz", mp.u_prox_at_zeta);
    }

    let mus_tail = tr.squeeze_ext10_vec(b"whir_mus", 3, true);
    let th_evs = tr.squeeze_ext10_vec(b"whir_th_evs", 4, true);
    let th_gms = tr.squeeze_ext10_vec(b"whir_th_gms", 4, true);
    let mus = [Ext10::ONE, mus_tail[0], mus_tail[1], mus_tail[2]];

    let mut f_joint_at_zeta = Ext10::ZERO;
    for m_idx in 0..4 {
        let mp = &prf.matrix_parts[m_idx];
        let fm_z = mp
            .u_prox_at_zeta
            .add(th_evs[m_idx].mul(mp.u_eval_at_zeta))
            .add(th_gms[m_idx].mul(mp.p_gm_hat_at_zeta));
        f_joint_at_zeta = f_joint_at_zeta.add(mus[m_idx].mul(fm_z));
    }

    // Build joint `w_row_all[0..total_rows]` once:
    let total_rows: usize = shapes.iter().map(|s| s.r_total).sum();
    let mut w_row_all = Vec::with_capacity(total_rows);
    for m_idx in 0..4 {
        let sh = &shapes[m_idx];
        let mu = mus[m_idx];
        let eq_row = build_eq_table_lsb_ext10(&z_chals[m_idx][sh.mc..]);
        let mut wr = vec![Ext10::ZERO; sh.r_total];
        for (r, &g_val) in gammas_per_m[m_idx].iter().enumerate() {
            wr[r] = mu.mul(g_val);
        }
        for l in 0..10 {
            wr[sh.rd + 20 + l] = mu.mul(Ext10::basis(l));
        }
        let tev = mu.mul(th_evs[m_idx]);
        for r in 0..sh.rd {
            wr[r] = wr[r].add(tev.mul(eq_row[r]));
        }
        let tgm = mu.mul(th_gms[m_idx]);
        let bgm = bgms[m_idx];
        for l in 0..10 {
            let gl = tgm.mul(Ext10::basis(l));
            wr[sh.rd + l] = wr[sh.rd + l].add(gl);
            wr[sh.rd + 10 + l] = wr[sh.rd + 10 + l].add(gl.mul(bgm));
        }
        w_row_all.extend_from_slice(&wr);
    }
    let n0 = shapes[0].n0;

    verify_progressive_whir_cascade(
        f_joint_at_zeta,
        &zeta,
        &ONLINE_WHIR_STAGES,
        ProgressiveCascadeDomains {
            leaf_dom: ONLINE_FOLD_LEAF_DOM_50,
            node_dom: ONLINE_FOLD_NODE_DOM_50,
        },
        &prf.cascade_levels,
        &prf.final_poly,
        |s0_cols, tr_cb| {
            if prf.s0_salts.len() != s0_cols.len()
                || prf.s0_joint_col_vals.len() != s0_cols.len() * total_rows
            {
                return Err("online Stage-0 column/salt count mismatch".into());
            }
            if prf.s0_joint_col_vals.iter().any(|&v| v >= P_U32) {
                return Err("non-canonical BabyBear felt in s0_joint_col_vals".into());
            }
            let mut raw = Vec::with_capacity(s0_cols.len() * 32);
            for s in &prf.s0_salts {
                raw.extend_from_slice(s);
            }
            tr_cb.absorb_bytes(b"onl_s0_salts", &raw);
            let mut pk = Vec::new();
            pack_bb_31b(&prf.s0_joint_col_vals, &mut pk);
            tr_cb.absorb_bytes(b"onl_s0_cols", &pk);

            let leaf_hashes: Vec<Digest400> = (0..s0_cols.len())
                .into_par_iter()
                .map(|ui| {
                    let col = &prf.s0_joint_col_vals[ui * total_rows..(ui + 1) * total_rows];
                    hash_joint_online_s0_col50(joint_nonce, s0_cols[ui], &prf.s0_salts[ui], col)
                })
                .collect();
            let int_h = prf
                .s0_multiproof
                .verify_counted(
                    ONLINE_S0_NODE_DOM_50,
                    joint_nonce,
                    joint_root,
                    n0,
                    s0_cols,
                    &leaf_hashes,
                )
                .ok_or_else(|| "online Stage-0 Merkle multiproof failed".to_string())?;

            let evals: Vec<Ext10> = (0..s0_cols.len())
                .into_par_iter()
                .map(|ui| {
                    let col = &prf.s0_joint_col_vals[ui * total_rows..(ui + 1) * total_rows];
                    dot_ext10_bb(&w_row_all, col)
                })
                .collect();
            let map: BTreeMap<usize, Ext10> = s0_cols.iter().copied().zip(evals).collect();
            Ok((map, s0_cols.len() + int_h))
        },
        tr,
    )
}

// ================================================================================================
// §6. Integer-Millibit `[CDHZ25]` / `[DKT26]` Composed RBR & QROM Soundness Calculator
// ================================================================================================

pub type MilliBits = i64;

/// `floor(1000 * log2(P^{10} - P)) = 309_068` (`2^{309068} < (P^{10} - P)^{1000} < P^{10000} < 2^{309069}`).
pub const FIELD_MILLIBITS: MilliBits = 309_068;
/// `8000 * 50 = 400_000` millibits (`400`-bit `cSHAKE256` Merkle digests).
pub const DIGEST_MILLIBITS: MilliBits = 400_000;
/// `ceil(1000 * log2(320))` (`[CDHZ25]` Theorems A.1 & 6.9).
pub const QROM_RBR_CONST: MilliBits = 8_322;
/// `ceil(1000 * log2(6380))` (`[CDHZ25]` Theorems 11.3 & 8.3 + 512-bit transcript chain).
pub const QROM_MERKLE_CONST: MilliBits = 12_640;
/// Round-offset & verifier-query slack for `t >= 2^{24}`, `k < 512`, `q_V + k <= 32_768`.
pub const QROM_ROUND_SLACK: MilliBits = 23;
pub const STAGE_LIST_CAP: u128 = 16_384;

pub fn log2_lo(x: u128) -> MilliBits {
    assert!(x > 0);
    let lz = x.leading_zeros();
    let exponent = (127 - lz) as i64;
    let mut y = (x << lz) >> 64;
    let mut frac = 0i64;
    for bit in (0..24).rev() {
        y = (y * y) >> 63;
        if y >= 1u128 << 64 {
            y >>= 1;
            frac |= 1 << bit;
        }
    }
    exponent * 1000 + (frac * 1000) / (1 << 24)
}

pub fn log2_hi(x: u128) -> MilliBits {
    if x.is_power_of_two() {
        log2_lo(x)
    } else {
        log2_lo(x) + 2
    }
}

pub fn log2_one_plus(d: MilliBits) -> MilliBits {
    const EIGHTHS: [i64; 8] = [1000, 918, 841, 772, 708, 649, 595, 546];
    assert!(d >= 0);
    let steps = d / 125;
    let shift = steps / 8;
    if shift >= 40 {
        return 1;
    }
    (((1443 * EIGHTHS[(steps % 8) as usize] + 999) / 1000) >> shift).min(999) + 1
}

pub fn sum_bits(a: MilliBits, b: MilliBits) -> MilliBits {
    a.min(b) - log2_one_plus((a - b).abs())
}

pub fn query_bits_without_replacement(
    n: u128,
    agreement: u128,
    queries: usize,
) -> Option<MilliBits> {
    if agreement < queries as u128 {
        return None;
    }
    assert!(agreement <= n);
    let mut mantissa = 1u128 << 64;
    let mut exponent = 0i64;
    for i in 0..queries as u128 {
        mantissa = (mantissa * (agreement - i)).div_ceil(n - i);
        while mantissa < 1u128 << 63 {
            mantissa *= 2;
            exponent += 1;
        }
    }
    Some(exponent * 1000 + 64_000 - log2_hi(mantissa))
}

pub fn query_bits_maclaurin(n: u128, agreement: u128, queries: usize) -> MilliBits {
    assert!(agreement <= n && n > 0);
    let mut mantissa = 1u128 << 64;
    let mut exponent = 0i64;
    for _ in 0..queries {
        mantissa = (mantissa * agreement).div_ceil(n);
        while mantissa < 1u128 << 63 {
            mantissa *= 2;
            exponent += 1;
        }
    }
    exponent * 1000 + 64_000 - log2_hi(mantissa)
}

pub fn johnson_list(n: u128, agree: u128, d: u128) -> Option<u128> {
    let den = (agree * agree).checked_sub(n * d).filter(|&v| v > 0)?;
    Some(n * agree.checked_sub(d)? / den)
}

pub fn interpolation_margin_o1(
    n: u128,
    d: u128,
    a: u128,
    m: u128,
    big_d: u128,
) -> Option<(u128, i128)> {
    let big_m = big_d.min((m * a).checked_sub(big_d + 1)? / d);
    if big_m == 0 {
        return None;
    }
    let cap_a = (m * a - big_d) as i128;
    let cap_b = (big_d + 1) as i128;
    let mm = big_m as i128;
    let dd = d as i128;
    let sum1 = mm * (mm + 1) / 2;
    let sum2 = mm * (mm + 1) * (2 * mm + 1) / 6;
    let lhs = cap_a * cap_b * (mm + 1) - (cap_a + dd * cap_b) * sum1 + dd * sum2;

    let ss = big_m.min(m - 1) as i128;
    let m_i = m as i128;
    let s_sum1 = ss * (ss + 1) / 2;
    let s_sum2 = ss * (ss + 1) * (2 * ss + 1) / 6;
    let rhs = (n as i128) * (m_i * cap_b * (ss + 1) - (m_i + cap_b) * s_sum1 + s_sum2);
    Some((big_m, lhs - rhs))
}

fn interpolation_witness(n: u128, d: u128, a: u128, m: u128) -> Option<(u128, u128)> {
    let margin =
        |big_d: u128| interpolation_margin_o1(n, d, a, m, big_d).map_or(i128::MIN, |v| v.1);
    let (mut lo, mut hi) = (
        1u128,
        ((2 * m + 1) * (2 * m + 1) * n).div_ceil(12 * d).max(2),
    );
    while hi - lo > 2 {
        let third = (hi - lo) / 3;
        let (left, right) = (lo + third, hi - third);
        if margin(left) < margin(right) {
            lo = left + 1;
        } else {
            hi = right - 1;
        }
    }
    let peak = (lo..=hi).max_by_key(|&v| margin(v))?;
    if margin(peak) <= 0 {
        return None;
    }
    let (mut lo, mut hi) = (1u128, peak);
    while lo < hi {
        let mid = lo + (hi - lo) / 2;
        if margin(mid) > 0 {
            hi = mid;
        } else {
            lo = mid + 1;
        }
    }
    interpolation_margin_o1(n, d, a, m, lo)
        .filter(|&(_, mg)| mg > 0)
        .map(|(bm, _)| (lo, bm))
}

fn affine_fold_numerator(n: u128, d: u128, a: u128) -> Option<u128> {
    let b = a.checked_sub(1)?;
    let list = johnson_list(n, b, d + 1)?;
    let list0 = johnson_list(n, b, d)?;
    let mut m = 1u128;
    while m <= 1024 {
        if let Some((big_d, big_m)) = interpolation_witness(n, d, a, m) {
            let nonpersistent = (2 * log2_hi(big_d))
                .max(2000 + 2 * log2_hi(d) + 2 * log2_hi(big_m) + 3 * log2_hi(big_d))
                + 1000
                + 2 * log2_hi(n);
            if nonpersistent < FIELD_MILLIBITS {
                return Some(list + 2 * list0 + 1);
            }
        }
        m *= 2;
    }
    None
}

fn stage_lists(fibers: u128, blowup: u128, folds: u32, a: u128) -> Option<u128> {
    let mut worst = 0u128;
    for level in 0..folds {
        let scale = 1u128 << level;
        let n = fibers * scale;
        worst = worst.max(affine_fold_numerator(n, n / blowup + 2, a * scale)?);
    }
    (u128::from(folds) * worst + 1 < STAGE_LIST_CAP).then_some(worst)
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct WhirStageSoundnessBound {
    pub blowup: usize,
    pub step_vars: usize,
    pub queries: usize,
    pub fibers: u128,
    pub agreement: u128,
    pub word_list: u128,
    pub list: u128,
    pub query_bits: MilliBits,
    pub fold_bits: MilliBits,
}

pub fn compute_whir_stage_bound(
    blowup: usize,
    step_vars: usize,
    queries: usize,
    rem_after: usize,
    agreement_override: Option<u128>,
) -> Option<WhirStageSoundnessBound> {
    let fibers = (blowup as u128) << rem_after;
    let folds = step_vars as u32;
    let top = fibers.checked_sub(u128::from(folds))?;
    let a = match agreement_override {
        Some(ov) => ov.min(top),
        None => {
            stage_lists(fibers, blowup as u128, folds, top)?;
            let (mut lo, mut hi) = (1u128, top);
            while lo < hi {
                let mid = lo + (hi - lo) / 2;
                if stage_lists(fibers, blowup as u128, folds, mid).is_some() {
                    hi = mid;
                } else {
                    lo = mid + 1;
                }
            }
            lo
        }
    };
    let list = stage_lists(fibers, blowup as u128, folds, a)?;
    let points = fibers << folds;
    let word_list = johnson_list(points, a << folds, points / (blowup as u128) + 2)?;
    let qb_fib = query_bits_without_replacement(
        fibers,
        a + u128::from(folds),
        queries.min(fibers as usize),
    )?;
    let qb_mac = query_bits_maclaurin(points, (a + u128::from(folds)) << folds, queries);
    Some(WhirStageSoundnessBound {
        blowup,
        step_vars,
        queries,
        fibers,
        agreement: a,
        word_list,
        list,
        query_bits: qb_fib.min(qb_mac),
        fold_bits: FIELD_MILLIBITS - log2_hi(list),
    })
}

pub fn mask_line_bad_challenges(blowup: usize, rem: usize, m: u128) -> (u128, u128) {
    let fibers = (blowup as u128) << rem;
    let k = (1u128 << rem) + 2;
    let big_d = k - 1;
    let covers = |a: u128| (2 * m * a) * (2 * m * a) >= (2 * m + 1) * (2 * m + 1) * fibers * k;
    let (mut lo, mut hi) = (1u128, fibers);
    while lo < hi {
        let mid = lo + (hi - lo) / 2;
        if covers(mid) {
            hi = mid;
        } else {
            lo = mid + 1;
        }
    }
    let cube = (2 * m + 1) * (2 * m + 1) * (2 * m + 1);
    let b_cf = (cube * fibers * fibers).div_ceil(3 * big_d);
    (lo, b_cf)
}

pub fn compute_whir_cascade_soundness(
    log_cells: usize,
    num_claims: usize,
    front_sc_rounds: usize,
    specs: &[(usize, usize, usize)],
) -> (
    MilliBits,
    MilliBits,
    u128,
    MilliBits,
    Vec<WhirStageSoundnessBound>,
) {
    let mut rem = log_cells;
    let mut base = Vec::with_capacity(specs.len());
    for &(b, s, q) in specs {
        rem -= s;
        base.push(compute_whir_stage_bound(b, s, q, rem, None).expect("valid WHIR stage"));
    }
    let (b0, s0, q0) = specs[0];
    let rem0 = log_cells - s0;

    (3..=512u128)
        .into_par_iter()
        .filter_map(|m| {
            let (thr, b_cf) = mask_line_bad_challenges(b0, rem0, m);
            let mut stages = base.clone();
            if thr > base[0].agreement {
                let st0 = compute_whir_stage_bound(b0, s0, q0, rem0, Some(thr))?;
                stages[0] = st0;
            }
            let pairs = johnson_list(stages[0].fibers, stages[0].agreement, (1u128 << rem0) + 1)
                .expect("Johnson pairs");
            let mask_bits = FIELD_MILLIBITS - log2_hi((b_cf + pairs).max(1));

            let mut events = Vec::with_capacity(4 + front_sc_rounds + stages.len() * 3);
            events.push(mask_bits);
            events
                .push(FIELD_MILLIBITS - log2_hi((num_claims.max(1) as u128) * stages[0].word_list));
            for _ in 0..front_sc_rounds {
                events.push(FIELD_MILLIBITS - log2_hi(2 * stages[0].word_list));
            }
            let mut r_cur = log_cells;
            for (i, st) in stages.iter().enumerate() {
                let deg = (1u128 << r_cur) + 2;
                let ood = (2 * (FIELD_MILLIBITS - log2_hi(deg)) + 1000 - 2 * log2_hi(st.word_list))
                    .min(FIELD_MILLIBITS - log2_hi(2 * st.word_list));
                events.push(ood);
                for _ in 0..st.step_vars {
                    events.push(st.fold_bits);
                }
                let mut q_b = st.query_bits - 1000;
                if let Some(next) = stages.get(i + 1) {
                    let batch_b =
                        FIELD_MILLIBITS - log2_hi((st.queries as u128 + 2) * next.word_list) - 1000;
                    q_b = q_b.min(batch_b);
                }
                events.push(q_b);
                r_cur -= st.step_vars;
            }

            let worst_round = *events.iter().min().unwrap();
            let union_bits = events[1..]
                .iter()
                .fold(events[0], |acc, &b| sum_bits(acc, b));
            Some((union_bits, worst_round, m, mask_bits, stages))
        })
        .max_by(|a, b| a.0.cmp(&b.0).then_with(|| b.2.cmp(&a.2)))
        .expect("feasible WHIR cascade soundness")
}

pub fn qrom_sum_bits(rbr_bits: MilliBits, log_t: MilliBits) -> MilliBits {
    sum_bits(
        rbr_bits - QROM_RBR_CONST - QROM_ROUND_SLACK - 2 * log_t,
        DIGEST_MILLIBITS - QROM_MERKLE_CONST - QROM_ROUND_SLACK - 3 * log_t,
    )
}

pub fn compute_qrom_work_bits(rbr_bits: MilliBits, rounds: usize) -> MilliBits {
    assert!(
        rounds < 512,
        "QROM_ROUND_SLACK requires k < 512, got {rounds}"
    );
    let rbr_term = (rbr_bits - QROM_RBR_CONST - QROM_ROUND_SLACK) / 2;
    let dig_term = (DIGEST_MILLIBITS - QROM_MERKLE_CONST - QROM_ROUND_SLACK) / 3;
    let (lo, hi) = (24_000, rbr_term.min(dig_term));
    assert!(qrom_sum_bits(rbr_bits, lo) >= 0 && hi >= lo);
    (lo..=hi)
        .rev()
        .find(|&w| qrom_sum_bits(rbr_bits, w) >= 0)
        .unwrap()
}

pub fn classical_sum_bits(rbr_bits: MilliBits, log_t: MilliBits) -> MilliBits {
    sum_bits(rbr_bits - log_t, DIGEST_MILLIBITS - 2_000 - 2 * log_t)
}

pub fn compute_classical_work_bits(rbr_bits: MilliBits) -> MilliBits {
    let hi = rbr_bits.min((DIGEST_MILLIBITS - 2_000) / 2);
    (0..=hi)
        .rev()
        .find(|&w| classical_sum_bits(rbr_bits, w) >= 0)
        .unwrap()
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Full24LSoundnessSummary {
    pub field_millibits: MilliBits,
    pub digest_millibits: MilliBits,
    pub total_interactive_rounds: usize,
    pub worst_round_rbr_bits: MilliBits,
    pub composed_union_rbr_bits: MilliBits,
    pub qrom_work_bits: MilliBits,
    pub qrom_work_bits_from_worst_round: MilliBits,
    pub classical_work_bits: MilliBits,
    pub d1b_union_rbr_bits: MilliBits,
    pub einsum_union_rbr_bits: MilliBits,
    pub pub_weight_whir_union_bits: MilliBits,
    pub pub_weight_mask_m: u128,
    pub pub_weight_mask_bits: MilliBits,
    pub online_whir_union_bits: MilliBits,
    pub online_mask_m: u128,
    pub online_mask_bits: MilliBits,
}

/// Deterministic integer-millibit Composed Soundness Calculator for `Full24LayerQwen35Receipt`:
/// charges every `D1b` tuple compression / pole / GKR round, every `BlindedEinSum` / linear weld
/// round, and both `PublicWeight` & `Online` Johnson-radius WHIR cascades.
pub fn compute_full_24l_composed_soundness(
    range_dims: &[(usize, usize)],
    lut_dims_and_cols: &[(usize, usize, usize)],
    einsum_round_counts: &[usize],
    num_weight_claims: usize,
    num_online_claims_total: usize,
    total_interactive_rounds: usize,
) -> Full24LSoundnessSummary {
    assert!(total_interactive_rounds < 512);

    // 1. Charge all `D1b` range & tuple-LUT rounds:
    let mut d1b_events: Vec<MilliBits> = Vec::new();
    for &(m_wit, m_tab) in range_dims {
        let poles = (1u128 << m_wit) + (1u128 << m_tab);
        d1b_events.push(FIELD_MILLIBITS - log2_hi(poles));
        for step in 0..=m_wit {
            d1b_events.push(FIELD_MILLIBITS); // `eta`
            for _ in 0..step {
                d1b_events.push(FIELD_MILLIBITS - log2_hi(3)); // cubic GKR round
            }
            d1b_events.push(FIELD_MILLIBITS); // `r_bit`
        }
    }
    for &(m_wit, m_tab, n_cols) in lut_dims_and_cols {
        let deg_c = (n_cols.saturating_sub(1).max(1)) as u128;
        let bad_beta = deg_c * (1u128 << m_tab) + deg_c * (1u128 << (2 * m_tab - 1));
        d1b_events.push(FIELD_MILLIBITS - log2_hi(bad_beta));
        let poles = (1u128 << m_wit) + (1u128 << m_tab);
        d1b_events.push(FIELD_MILLIBITS - log2_hi(poles));
        for step in 0..=m_wit {
            d1b_events.push(FIELD_MILLIBITS);
            for _ in 0..step {
                d1b_events.push(FIELD_MILLIBITS - log2_hi(3));
            }
            d1b_events.push(FIELD_MILLIBITS);
        }
    }
    let worst_d1b = *d1b_events.iter().min().unwrap();
    let d1b_union = d1b_events[1..]
        .iter()
        .fold(d1b_events[0], |acc, &b| sum_bits(acc, b));

    // 2. Charge all 64 `BlindedEinSum` checks + Schwartz-Zippel `z_*` + linear welds:
    let mut es_events: Vec<MilliBits> = Vec::new();
    for &m in einsum_round_counts {
        es_events.push(FIELD_MILLIBITS - log2_hi(28)); // initial `z_*` SZ check
        es_events.push(FIELD_MILLIBITS); // `rho`
        for _ in 0..m {
            es_events.push(FIELD_MILLIBITS - log2_hi(3)); // degree-3 sumcheck round
        }
    }
    // 18 direct linear welds + `pad_gam` (degree <= 22):
    for _ in 0..18 {
        es_events.push(FIELD_MILLIBITS - log2_hi(22));
    }
    let worst_es = *es_events.iter().min().unwrap();
    let einsum_union = es_events[1..]
        .iter()
        .fold(es_events[0], |acc, &b| sum_bits(acc, b));

    // 3. Charge `PublicWeightOpeningProof24L` (`mc = 22, mr = 9` -> `31` front rounds):
    let (pub_union, pub_worst, pub_m, pub_mask, _) =
        compute_whir_cascade_soundness(22, num_weight_claims, 9 + 22, &PUBLIC_WEIGHT_WHIR_STAGES);

    // 4. Charge `OnlineWhirBatchOpeningProofExt10` (`mc = 19, mr <= 7`, `4` matrices + `20` csc):
    let (onl_union, onl_worst, onl_m, onl_mask, _) = compute_whir_cascade_soundness(
        20,
        num_online_claims_total,
        (19 + 7) * 4 + 20,
        &ONLINE_WHIR_STAGES,
    );

    let worst_round_rbr_bits = worst_d1b.min(worst_es).min(pub_worst).min(onl_worst);
    let composed_union_rbr_bits = sum_bits(
        sum_bits(d1b_union, einsum_union),
        sum_bits(pub_union, onl_union),
    );
    let qrom_work_bits = compute_qrom_work_bits(composed_union_rbr_bits, total_interactive_rounds);
    let qrom_work_bits_from_worst_round =
        compute_qrom_work_bits(worst_round_rbr_bits, total_interactive_rounds);
    let classical_work_bits = compute_classical_work_bits(composed_union_rbr_bits);

    Full24LSoundnessSummary {
        field_millibits: FIELD_MILLIBITS,
        digest_millibits: DIGEST_MILLIBITS,
        total_interactive_rounds,
        worst_round_rbr_bits,
        composed_union_rbr_bits,
        qrom_work_bits,
        qrom_work_bits_from_worst_round,
        classical_work_bits,
        d1b_union_rbr_bits: d1b_union,
        einsum_union_rbr_bits: einsum_union,
        pub_weight_whir_union_bits: pub_union,
        pub_weight_mask_m: pub_m,
        pub_weight_mask_bits: pub_mask,
        online_whir_union_bits: onl_union,
        online_mask_m: onl_m,
        online_mask_bits: onl_mask,
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn test_shift_monomial_kronecker_and_composed_soundness_floor() {
        let mut tr = Ext10Transcript::new(b"test-kronecker");
        tr.absorb_u32(b"init", 1);
        let tau = tr.squeeze_ext10(b"tau", true);
        let alphas = tr.squeeze_ext10_vec(b"al", 6, true);
        let y_pts = vec![7u32, 123_456, 2_013_265_900];
        let mut w_acc = vec![Ext10::ZERO; 1 << 10];
        add_shift_monomials_to_w_acc(&mut w_acc, &y_pts, tau);
        for &a in &alphas {
            w_acc = fold_ext10(&w_acc, a);
        }
        let mut want = vec![Ext10::ZERO; 1 << 4];
        let mut tp = tau;
        for &y in &y_pts {
            let mut yp = y;
            let mut pref = tp;
            for &ab in &alphas {
                pref = pref.mul(Ext10::ONE.sub(ab).add(ab.scale_bb(yp)));
                yp = bmul(yp, yp);
            }
            let mut cur = pref;
            for fw in &mut want {
                *fw = fw.add(cur);
                cur = cur.scale_bb(yp);
            }
            tp = tp.mul(tau);
        }
        assert_eq!(w_acc, want);

        let range_dims = vec![
            (24, 9),
            (24, 13),
            (24, 13),
            (22, 13),
            (24, 16),
            (24, 16),
            (24, 16),
            (18, 16),
        ];
        let lut_dims = vec![
            (23, 15, 2),
            (19, 15, 2),
            (15, 15, 2),
            (15, 15, 2),
            (17, 17, 5),
        ];
        let es_rounds = vec![20usize; 64];
        let s =
            compute_full_24l_composed_soundness(&range_dims, &lut_dims, &es_rounds, 24, 320, 480);
        assert!(s.composed_union_rbr_bits >= 265_000, "{s:?}");
        assert!(s.qrom_work_bits >= 128_000, "{s:?}");
        assert!(s.classical_work_bits >= 190_000, "{s:?}");
    }
}
