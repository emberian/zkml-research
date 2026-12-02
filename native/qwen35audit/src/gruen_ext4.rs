//! `124`-bit `BabyBear Ext4` (`X^4 - 11`) `Gruen` `{0, ∞}` Mode-2 `EinSumcheck` (`0` prover inversions!),
//! strict-lower-triangularity zerocheck `(1 - SLT) ⊙ L == 0`, helper-free `D1b` projective fraction-tree
//! LogUp-GKR (`ProveKit v2` §3.2 subdomain-lifted `[0, 4096)` WY remainder range proof), and delayed
//! block-bind (`b -> j -> k`, `l_0 = 5`) 7-bucket 0-mul E2M1 `MXFP4` Horner prover & verifier.

use crate::ext4::{
    badd, bsub, build_eq_suffix_tables_ext4, build_eq_table_lsb_ext4, eq_lin_ext4,
    eval_cubic_zero_one_two_inf_ext4, eval_quad_zero_one_inf_ext4, fold_bb_to_ext4, fold_ext4,
    ByteCursor, CShakeTranscript, Ext4, P, P_U32,
};
use rayon::prelude::*;
use std::ops::{Add, Mul, Neg, Sub};

// ===========================================================================
// §1. `124`-Bit `Ext4` `Gruen` `{0, ∞}` Mode-2 `EinSumcheck` (`0` Prover Inversions)
// ===========================================================================

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum GruenRoundExt4Msg {
    TwoPoint { q0: Ext4, q_inf: Ext4 },
    ZeroEqFallback { q0: Ext4, q_inf: Ext4, q1: Ext4 },
}

impl GruenRoundExt4Msg {
    pub fn write_to(&self, out: &mut Vec<u8>) {
        match *self {
            Self::TwoPoint { q0, q_inf } => {
                out.push(0);
                out.extend_from_slice(&q0.to_bytes());
                out.extend_from_slice(&q_inf.to_bytes());
            }
            Self::ZeroEqFallback { q0, q_inf, q1 } => {
                out.push(1);
                out.extend_from_slice(&q0.to_bytes());
                out.extend_from_slice(&q_inf.to_bytes());
                out.extend_from_slice(&q1.to_bytes());
            }
        }
    }

    pub fn read_from(cur: &mut ByteCursor) -> Result<Self, String> {
        match cur.read_u8()? {
            0 => Ok(Self::TwoPoint {
                q0: cur.read_ext4()?,
                q_inf: cur.read_ext4()?,
            }),
            1 => Ok(Self::ZeroEqFallback {
                q0: cur.read_ext4()?,
                q_inf: cur.read_ext4()?,
                q1: cur.read_ext4()?,
            }),
            tag => Err(format!("invalid GruenRoundExt4Msg tag {tag}")),
        }
    }
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct GruenMode2Ext4Proof {
    pub claim: Ext4,
    pub mu_s: usize,
    pub kappa: usize,
    pub rounds: Vec<GruenRoundExt4Msg>,
    pub terminal_openings: (Ext4, Ext4),
}

impl GruenMode2Ext4Proof {
    pub fn write_to(&self, out: &mut Vec<u8>) {
        out.extend_from_slice(&self.claim.to_bytes());
        out.push(self.mu_s as u8);
        out.push(self.kappa as u8);
        for r in &self.rounds {
            r.write_to(out);
        }
        out.extend_from_slice(&self.terminal_openings.0.to_bytes());
        out.extend_from_slice(&self.terminal_openings.1.to_bytes());
    }

    pub fn read_from(cur: &mut ByteCursor) -> Result<Self, String> {
        let claim = cur.read_ext4()?;
        let mu_s = cur.read_u8()? as usize;
        let kappa = cur.read_u8()? as usize;
        if mu_s + kappa == 0 || mu_s + kappa > 30 {
            return Err("invalid GruenMode2Ext4Proof dimensions".to_string());
        }
        let m = mu_s + kappa;
        let mut rounds = Vec::with_capacity(m);
        for _ in 0..m {
            rounds.push(GruenRoundExt4Msg::read_from(cur)?);
        }
        let open_a = cur.read_ext4()?;
        let open_b = cur.read_ext4()?;
        Ok(Self {
            claim,
            mu_s,
            kappa,
            rounds,
            terminal_openings: (open_a, open_b),
        })
    }
}

fn gruen_f2_round_evals_ext4(
    left: &[Ext4],
    right: &[Ext4],
    suf_eq: &[Ext4],
    kappa: usize,
) -> (Ext4, Ext4, Ext4) {
    let rem_h_pairs = suf_eq.len();
    let nk = 1usize << kappa;
    let stride_p = rem_h_pairs * 2;
    let mut q0_by_h = vec![Ext4::ZERO; rem_h_pairs];
    let mut qinf_by_h = vec![Ext4::ZERO; rem_h_pairs];
    let mut q1_by_h = vec![Ext4::ZERO; rem_h_pairs];

    for q in 0..nk {
        let base = q * stride_p;
        for h_rem in 0..rem_h_pairs {
            let idx0 = base + 2 * h_rem;
            let a0 = left[idx0];
            let a1 = left[idx0 + 1];
            let b0 = right[idx0];
            let b1 = right[idx0 + 1];
            let da = a1.sub(a0);
            let db = b1.sub(b0);
            q0_by_h[h_rem] = q0_by_h[h_rem].add(a0.mul(b0));
            qinf_by_h[h_rem] = qinf_by_h[h_rem].add(da.mul(db));
            q1_by_h[h_rem] = q1_by_h[h_rem].add(a1.mul(b1));
        }
    }

    let mut q0 = Ext4::ZERO;
    let mut q_inf = Ext4::ZERO;
    let mut q1 = Ext4::ZERO;
    for h_rem in 0..rem_h_pairs {
        let w = suf_eq[h_rem];
        q0 = q0.add(w.mul(q0_by_h[h_rem]));
        q_inf = q_inf.add(w.mul(qinf_by_h[h_rem]));
        q1 = q1.add(w.mul(q1_by_h[h_rem]));
    }
    (q0, q_inf, q1)
}

/// Prove `claim = sum_{h, p} eq(z_s, h) * left[h, p] * right[h, p]` (`h` at low `mu_s` bits, `p` at high `kappa` bits)
/// over `124`-bit `Ext4` challenges using **zero prover inversions**! Returns `(proof, challenges)`.
pub fn prove_gruen_einsum_mode2_ext4(
    left_tab: &[Ext4],
    right_tab: &[Ext4],
    mu_s: usize,
    kappa: usize,
    z_s: &[Ext4],
    tr: &mut CShakeTranscript,
) -> (GruenMode2Ext4Proof, Vec<Ext4>) {
    let m = mu_s + kappa;
    assert_eq!(left_tab.len(), 1usize << m);
    assert_eq!(right_tab.len(), 1usize << m);
    assert_eq!(z_s.len(), mu_s);

    let ns = 1usize << mu_s;
    let nk = 1usize << kappa;
    let eq_h = build_eq_table_lsb_ext4(z_s);
    let mut claim = Ext4::ZERO;
    for q in 0..nk {
        let base = q << mu_s;
        for h in 0..ns {
            claim = claim.add(eq_h[h].mul(left_tab[base + h].mul(right_tab[base + h])));
        }
    }

    tr.absorb_ext4(b"gruen_claim", claim);
    tr.absorb_ext4_slice(b"gruen_zs", z_s);

    let suf_tables = build_eq_suffix_tables_ext4(z_s);
    let mut l_cur = left_tab.to_vec();
    let mut r_cur = right_tab.to_vec();
    let mut rounds = Vec::with_capacity(m);
    let mut challenges = Vec::with_capacity(m);

    for u in 0..mu_s {
        let suf = &suf_tables[mu_s - 1 - u];
        let (q0, q_inf, q1_dir) = gruen_f2_round_evals_ext4(&l_cur, &r_cur, suf, kappa);
        let msg = if z_s[u].is_zero() {
            tr.absorb_ext4(b"gruen_q0", q0);
            tr.absorb_ext4(b"gruen_qinf", q_inf);
            tr.absorb_ext4(b"gruen_q1_fb", q1_dir);
            GruenRoundExt4Msg::ZeroEqFallback {
                q0,
                q_inf,
                q1: q1_dir,
            }
        } else {
            tr.absorb_ext4(b"gruen_q0", q0);
            tr.absorb_ext4(b"gruen_qinf", q_inf);
            GruenRoundExt4Msg::TwoPoint { q0, q_inf }
        };
        rounds.push(msg);
        let ch = tr.squeeze_ext4(b"gruen_ch_s", true);
        challenges.push(ch);
        l_cur = fold_ext4(&l_cur, ch);
        r_cur = fold_ext4(&r_cur, ch);
    }

    for _v in 0..kappa {
        let half = l_cur.len() / 2;
        let mut q0 = Ext4::ZERO;
        let mut q_inf = Ext4::ZERO;
        for idx in 0..half {
            let a0 = l_cur[2 * idx];
            let a1 = l_cur[2 * idx + 1];
            let b0 = r_cur[2 * idx];
            let b1 = r_cur[2 * idx + 1];
            q0 = q0.add(a0.mul(b0));
            q_inf = q_inf.add(a1.sub(a0).mul(b1.sub(b0)));
        }
        tr.absorb_ext4(b"gruen_s_q0", q0);
        tr.absorb_ext4(b"gruen_s_qinf", q_inf);
        rounds.push(GruenRoundExt4Msg::TwoPoint { q0, q_inf });
        let ch = tr.squeeze_ext4(b"gruen_ch_k", true);
        challenges.push(ch);
        l_cur = fold_ext4(&l_cur, ch);
        r_cur = fold_ext4(&r_cur, ch);
    }

    let term = (l_cur[0], r_cur[0]);
    tr.absorb_ext4(b"gruen_term_a", term.0);
    tr.absorb_ext4(b"gruen_term_b", term.1);

    (
        GruenMode2Ext4Proof {
            claim,
            mu_s,
            kappa,
            rounds,
            terminal_openings: term,
        },
        challenges,
    )
}

/// Fail-closed `124`-bit `Ext4` Mode-2 `Gruen` `EinSumcheck` verifier. Returns recovered `challenges` on success.
pub fn verify_gruen_einsum_mode2_ext4(
    expected_claim: Ext4,
    z_s: &[Ext4],
    proof: &GruenMode2Ext4Proof,
    tr: &mut CShakeTranscript,
) -> Result<Vec<Ext4>, String> {
    let m = proof.mu_s + proof.kappa;
    if proof.claim != expected_claim {
        return Err("Gruen Mode-2 initial claim mismatch".to_string());
    }
    if z_s.len() != proof.mu_s || proof.rounds.len() != m {
        return Err("Gruen Mode-2 round/point length mismatch".to_string());
    }

    tr.absorb_ext4(b"gruen_claim", proof.claim);
    tr.absorb_ext4_slice(b"gruen_zs", z_s);

    let mut sigma = proof.claim;
    let mut challenges = Vec::with_capacity(m);

    for (i, &r) in z_s.iter().enumerate() {
        if r.is_zero() {
            match proof.rounds[i] {
                GruenRoundExt4Msg::ZeroEqFallback { q0, q_inf, q1 } => {
                    if q0 != sigma {
                        return Err(format!("Gruen ZeroEqFallback q0 != sigma at round {i}"));
                    }
                    tr.absorb_ext4(b"gruen_q0", q0);
                    tr.absorb_ext4(b"gruen_qinf", q_inf);
                    tr.absorb_ext4(b"gruen_q1_fb", q1);
                    let ch = tr.squeeze_ext4(b"gruen_ch_s", true);
                    challenges.push(ch);
                    sigma = eval_quad_zero_one_inf_ext4(q0, q1, q_inf, ch);
                }
                GruenRoundExt4Msg::TwoPoint { .. } => {
                    return Err(format!("expected ZeroEqFallback at round {i}"))
                }
            }
        } else {
            match proof.rounds[i] {
                GruenRoundExt4Msg::TwoPoint { q0, q_inf } => {
                    tr.absorb_ext4(b"gruen_q0", q0);
                    tr.absorb_ext4(b"gruen_qinf", q_inf);
                    let ch = tr.squeeze_ext4(b"gruen_ch_s", true);
                    challenges.push(ch);
                    let r_inv = r.inv().ok_or_else(|| "nonzero r failed inv".to_string())?;
                    let l0_q0 = Ext4::ONE.sub(r).mul(q0);
                    let q1 = r_inv.mul(sigma.sub(l0_q0));
                    sigma = eval_quad_zero_one_inf_ext4(q0, q1, q_inf, ch);
                }
                GruenRoundExt4Msg::ZeroEqFallback { .. } => {
                    return Err(format!("unexpected ZeroEqFallback at round {i}"))
                }
            }
        }
    }
    for (i, &round) in proof.rounds.iter().enumerate().skip(proof.mu_s) {
        match round {
            GruenRoundExt4Msg::TwoPoint { q0, q_inf } => {
                tr.absorb_ext4(b"gruen_s_q0", q0);
                tr.absorb_ext4(b"gruen_s_qinf", q_inf);
                let ch = tr.squeeze_ext4(b"gruen_ch_k", true);
                challenges.push(ch);
                let q1 = sigma.sub(q0);
                sigma = eval_quad_zero_one_inf_ext4(q0, q1, q_inf, ch);
            }
            GruenRoundExt4Msg::ZeroEqFallback { .. } => {
                return Err(format!("unexpected ZeroEqFallback in S phase round {i}"))
            }
        }
    }

    let (open_a, open_b) = proof.terminal_openings;
    tr.absorb_ext4(b"gruen_term_a", open_a);
    tr.absorb_ext4(b"gruen_term_b", open_b);

    if sigma != open_a.mul(open_b) {
        return Err("Gruen Mode-2 terminal sigma != open_a * open_b".to_string());
    }
    Ok(challenges)
}

// ===========================================================================
// §2. Strict-Lower-Triangularity Zerocheck `(1 - SLT(i, j)) * L[h, i, j] == 0`
// ===========================================================================

/// Public multilinear extension of `1 - SLT(i, j) = [i <= j]` on `{0,1}^{log_c} × {0,1}^{log_c}`
/// (`O(C^2)` = `4,096` ops at `C = 64`, `0` witness access!).
pub fn eval_upper_or_diag_indicator_mle(pt_i: &[Ext4], pt_j: &[Ext4]) -> Ext4 {
    assert_eq!(pt_i.len(), pt_j.len());
    let eq_i = build_eq_table_lsb_ext4(pt_i);
    let eq_j = build_eq_table_lsb_ext4(pt_j);
    let mut acc = Ext4::ZERO;
    for (i, &eq_iv) in eq_i.iter().enumerate() {
        let mut row_j = Ext4::ZERO;
        for &eq_jv in &eq_j[i..] {
            row_j = row_j.add(eq_jv);
        }
        acc = acc.add(eq_iv.mul(row_j));
    }
    acc
}

/// Prove `(1 - SLT(i, j)) * L[h, i, j] == 0` (`h` at bits `0..log_h`, `i` at `log_h..log_h+log_c`,
/// `j` at `log_h+log_c..log_h+2*log_c`) via 16-round `Ext4` Gruen Mode-2 zerocheck (`claim == 0`).
pub fn prove_strict_lower_tri_ext4(
    l_lsb_hij: &[u32],
    log_h: usize,
    log_c: usize,
    tr: &mut CShakeTranscript,
) -> (GruenMode2Ext4Proof, Vec<Ext4>) {
    let h_len = 1usize << log_h;
    let c_len = 1usize << log_c;
    let m = log_h + 2 * log_c;
    assert_eq!(l_lsb_hij.len(), 1usize << m);

    let z_s = tr.squeeze_ext4_vec(b"slt_zs", m, true);
    let mut ind_tab = vec![Ext4::ZERO; 1usize << m];
    let mut l_tab = vec![Ext4::ZERO; 1usize << m];
    for j in 0..c_len {
        for i in 0..c_len {
            let is_bad = if i <= j { Ext4::ONE } else { Ext4::ZERO };
            for h in 0..h_len {
                let idx = h + (i << log_h) + (j << (log_h + log_c));
                ind_tab[idx] = is_bad;
                l_tab[idx] = Ext4::from_bb(l_lsb_hij[idx]);
            }
        }
    }
    prove_gruen_einsum_mode2_ext4(&ind_tab, &l_tab, m, 0, &z_s, tr)
}

/// Verify `(1 - SLT) ⊙ L == 0` succinctly (`claim == 0` AND `open_a == eval_upper_or_diag_indicator_mle`)!
/// Returns `(point_hij, claimed_l_eval)` to be discharged against `L`'s `SuccinctExt4Pcs` commitment!
pub fn verify_strict_lower_tri_ext4(
    log_h: usize,
    log_c: usize,
    proof: &GruenMode2Ext4Proof,
    tr: &mut CShakeTranscript,
) -> Result<(Vec<Ext4>, Ext4), String> {
    let m = log_h + 2 * log_c;
    if proof.mu_s != m || proof.kappa != 0 || !proof.claim.is_zero() {
        return Err("strict-lower-triangularity zerocheck requires claim == 0".to_string());
    }
    let z_s = tr.squeeze_ext4_vec(b"slt_zs", m, true);
    let chals = verify_gruen_einsum_mode2_ext4(Ext4::ZERO, &z_s, proof, tr)?;
    let expected_ind =
        eval_upper_or_diag_indicator_mle(&chals[log_h..log_h + log_c], &chals[log_h + log_c..]);
    if proof.terminal_openings.0 != expected_ind {
        return Err("strict-lower-triangularity public indicator evaluation mismatch".to_string());
    }
    Ok((chals, proof.terminal_openings.1))
}

// ===========================================================================
// §3. Helper-Free `D1b` Projective Fraction-Tree LogUp-GKR (`ProveKit v2` §3.2 Subdomain Lifted)
// ===========================================================================

/// Per-round degree-3 `{p(0), p(1), p(2), p(∞)}` message in `Ext4` GKR layer sumcheck.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct CubicExt4RoundMsg {
    pub p0: Ext4,
    pub p1: Ext4,
    pub p2: Ext4,
    pub p_inf: Ext4,
}

impl CubicExt4RoundMsg {
    pub fn write_to(&self, out: &mut Vec<u8>) {
        out.extend_from_slice(&self.p0.to_bytes());
        out.extend_from_slice(&self.p1.to_bytes());
        out.extend_from_slice(&self.p2.to_bytes());
        out.extend_from_slice(&self.p_inf.to_bytes());
    }

    pub fn read_from(cur: &mut ByteCursor) -> Result<Self, String> {
        Ok(Self {
            p0: cur.read_ext4()?,
            p1: cur.read_ext4()?,
            p2: cur.read_ext4()?,
            p_inf: cur.read_ext4()?,
        })
    }
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct D1bLayerProof {
    pub rounds: Vec<CubicExt4RoundMsg>,
    pub p_lo: Ext4,
    pub p_hi: Ext4,
    pub q_lo: Ext4,
    pub q_hi: Ext4,
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct D1bDualLayerProof {
    pub rounds: Vec<CubicExt4RoundMsg>,
    pub p0_lo: Ext4,
    pub p0_hi: Ext4,
    pub q0_lo: Ext4,
    pub q0_hi: Ext4,
    pub p1_lo: Ext4,
    pub p1_hi: Ext4,
    pub q1_lo: Ext4,
    pub q1_hi: Ext4,
}

#[inline]
fn squeeze_non_base_ext4_d1b(tr: &mut CShakeTranscript, label: &[u8]) -> Ext4 {
    loop {
        let c = tr.squeeze_ext4(label, true);
        if c.0[1] != 0 || c.0[2] != 0 || c.0[3] != 0 {
            return c;
        }
    }
}

/// Complete dual-pole (`~2^{-194}` LogUp collision bound) `Ext4` Helper-Free `D1b` LogUp-GKR proof
/// that all `2^m_wit` entries of `R_rem` lie in `[0, 2^m_tab)`, using `ProveKit v2` §3.2 prefix
/// subdomain lifting on the `2^m_tab` multiplicity commitment (`0` helper columns!) and checking
/// BOTH `root_P0 == 0` and `root_P1 == 0` simultaneously over one shared GKR walk (`1` `z_leaf`).
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct D1bRangeExt4Proof {
    pub m_wit: usize,
    pub m_tab: usize,
    pub root_q: Ext4,
    pub root_q1: Ext4,
    pub layers: Vec<D1bDualLayerProof>,
    /// Terminal witness evaluation `R_rem_mle(z_leaf)` (verified against `R_rem`'s PCS!).
    pub rem_leaf_eval: Ext4,
    /// Terminal multiplicity evaluation `mult_mle(z_leaf[..m_tab])` (verified against `mult`'s PCS!).
    pub mult_leaf_eval: Ext4,
}

impl D1bRangeExt4Proof {
    pub fn write_to(&self, out: &mut Vec<u8>) {
        out.push(self.m_wit as u8);
        out.push(self.m_tab as u8);
        out.extend_from_slice(&self.root_q.to_bytes());
        out.extend_from_slice(&self.root_q1.to_bytes());
        out.extend_from_slice(&(self.layers.len() as u32).to_le_bytes());
        for lyr in &self.layers {
            out.extend_from_slice(&(lyr.rounds.len() as u32).to_le_bytes());
            for r in &lyr.rounds {
                r.write_to(out);
            }
            out.extend_from_slice(&lyr.p0_lo.to_bytes());
            out.extend_from_slice(&lyr.p0_hi.to_bytes());
            out.extend_from_slice(&lyr.q0_lo.to_bytes());
            out.extend_from_slice(&lyr.q0_hi.to_bytes());
            out.extend_from_slice(&lyr.p1_lo.to_bytes());
            out.extend_from_slice(&lyr.p1_hi.to_bytes());
            out.extend_from_slice(&lyr.q1_lo.to_bytes());
            out.extend_from_slice(&lyr.q1_hi.to_bytes());
        }
        out.extend_from_slice(&self.rem_leaf_eval.to_bytes());
        out.extend_from_slice(&self.mult_leaf_eval.to_bytes());
    }

    pub fn read_from(cur: &mut ByteCursor) -> Result<Self, String> {
        let m_wit = cur.read_u8()? as usize;
        let m_tab = cur.read_u8()? as usize;
        if m_wit == 0 || m_wit > 24 || m_tab == 0 || m_tab > m_wit {
            return Err("invalid D1bRangeExt4Proof dimensions".to_string());
        }
        let root_q = cur.read_ext4()?;
        let root_q1 = cur.read_ext4()?;
        let num_layers = cur.read_u32()? as usize;
        if num_layers != m_wit + 1 {
            return Err("D1b layer count mismatch".to_string());
        }
        let mut layers = Vec::with_capacity(num_layers);
        for _ in 0..num_layers {
            let n_rds = cur.read_u32()? as usize;
            if n_rds > m_wit {
                return Err("D1b round count overflow".to_string());
            }
            let mut rounds = Vec::with_capacity(n_rds);
            for _ in 0..n_rds {
                rounds.push(CubicExt4RoundMsg::read_from(cur)?);
            }
            layers.push(D1bDualLayerProof {
                rounds,
                p0_lo: cur.read_ext4()?,
                p0_hi: cur.read_ext4()?,
                q0_lo: cur.read_ext4()?,
                q0_hi: cur.read_ext4()?,
                p1_lo: cur.read_ext4()?,
                p1_hi: cur.read_ext4()?,
                q1_lo: cur.read_ext4()?,
                q1_hi: cur.read_ext4()?,
            });
        }
        let rem_leaf_eval = cur.read_ext4()?;
        let mult_leaf_eval = cur.read_ext4()?;
        Ok(Self {
            m_wit,
            m_tab,
            root_q,
            root_q1,
            layers,
            rem_leaf_eval,
            mult_leaf_eval,
        })
    }
}

/// Histogram multiplicities of `rem_table` in `[0, 2^m_tab)`. Returns `Err` if any cell is out of range.
pub fn compute_d1b_multiplicities(rem_table: &[u32], m_tab: usize) -> Result<Vec<u32>, String> {
    let tab_len = 1usize << m_tab;
    let mut mult = vec![0u32; tab_len];
    for (idx, &v) in rem_table.iter().enumerate() {
        if (v as usize) >= tab_len {
            return Err(format!("R_rem[{idx}] = {v} out of range [0, {tab_len})"));
        }
        mult[v as usize] += 1;
    }
    Ok(mult)
}

struct DualD1bLabels<'a> {
    root_q0: &'a [u8],
    root_q1: &'a [u8],
    eta1: &'a [u8],
    eta2: &'a [u8],
    eta3: &'a [u8],
    c: [&'a [u8]; 4],
    ch: &'a [u8],
    pq0: [&'a [u8]; 4],
    pq1: [&'a [u8]; 4],
    rbit: &'a [u8],
}

fn build_single_fraction_tree(
    p0: Vec<Ext4>,
    q0: Vec<Ext4>,
    m_wit: usize,
) -> (Vec<Vec<Ext4>>, Vec<Vec<Ext4>>) {
    let mut p_layers = Vec::with_capacity(m_wit + 2);
    let mut q_layers = Vec::with_capacity(m_wit + 2);
    p_layers.push(p0);
    q_layers.push(q0);
    for _lvl in 0..=m_wit {
        let prev_p = p_layers.last().unwrap();
        let prev_q = q_layers.last().unwrap();
        let next_len = prev_p.len() / 2;
        let (next_p, next_q): (Vec<Ext4>, Vec<Ext4>) = if next_len >= 1024 {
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
        p_layers.push(next_p);
        q_layers.push(next_q);
    }
    (p_layers, q_layers)
}

fn prove_dual_fraction_trees_gkr(
    p0_leaf: Vec<Ext4>,
    q0_leaf: Vec<Ext4>,
    p1_leaf: Vec<Ext4>,
    q1_leaf: Vec<Ext4>,
    m_wit: usize,
    labels: &DualD1bLabels<'_>,
    tr: &mut CShakeTranscript,
) -> (Ext4, Ext4, Vec<D1bDualLayerProof>, Vec<Ext4>) {
    let (p0_layers, q0_layers) = build_single_fraction_tree(p0_leaf, q0_leaf, m_wit);
    let (p1_layers, q1_layers) = build_single_fraction_tree(p1_leaf, q1_leaf, m_wit);

    let root_p0 = p0_layers.last().unwrap()[0];
    let root_q0 = q0_layers.last().unwrap()[0];
    let root_p1 = p1_layers.last().unwrap()[0];
    let root_q1 = q1_layers.last().unwrap()[0];
    debug_assert!(
        root_p0.is_zero() && !root_q0.is_zero() && root_p1.is_zero() && !root_q1.is_zero()
    );

    tr.absorb_ext4(labels.root_q0, root_q0);
    tr.absorb_ext4(labels.root_q1, root_q1);

    let mut cur_pt: Vec<Ext4> = Vec::new();
    let mut cur_p0 = Ext4::ZERO;
    let mut cur_q0 = root_q0;
    let mut cur_p1 = Ext4::ZERO;
    let mut cur_q1 = root_q1;
    let mut layer_proofs = Vec::with_capacity(m_wit + 1);
    let two = Ext4::from_bb(2);

    for step in 0..=m_wit {
        let child_lvl = m_wit - step;
        let cp0 = &p0_layers[child_lvl];
        let cq0 = &q0_layers[child_lvl];
        let cp1 = &p1_layers[child_lvl];
        let cq1 = &q1_layers[child_lvl];

        let eta1 = tr.squeeze_ext4(labels.eta1, true);
        let eta2 = tr.squeeze_ext4(labels.eta2, true);
        let eta3 = tr.squeeze_ext4(labels.eta3, true);
        let _combined = cur_p0
            .add(eta1.mul(cur_q0))
            .add(eta2.mul(cur_p1))
            .add(eta3.mul(cur_q1));

        let half = 1usize << step;
        let mut p0l = (0..half).map(|i| cp0[2 * i]).collect::<Vec<_>>();
        let mut p0r = (0..half).map(|i| cp0[2 * i + 1]).collect::<Vec<_>>();
        let mut q0l = (0..half).map(|i| cq0[2 * i]).collect::<Vec<_>>();
        let mut q0r = (0..half).map(|i| cq0[2 * i + 1]).collect::<Vec<_>>();
        let mut p1l = (0..half).map(|i| cp1[2 * i]).collect::<Vec<_>>();
        let mut p1r = (0..half).map(|i| cp1[2 * i + 1]).collect::<Vec<_>>();
        let mut q1l = (0..half).map(|i| cq1[2 * i]).collect::<Vec<_>>();
        let mut q1r = (0..half).map(|i| cq1[2 * i + 1]).collect::<Vec<_>>();

        let mut eq_cur = build_eq_table_lsb_ext4(&cur_pt);
        let mut rounds = Vec::with_capacity(step);
        let mut sum_chals = Vec::with_capacity(step);

        for _r in 0..step {
            let h2 = eq_cur.len() / 2;
            let eval_idx = |idx: usize| -> [Ext4; 4] {
                let (e0, e1) = (eq_cur[2 * idx], eq_cur[2 * idx + 1]);
                let de = e1.sub(e0);
                let e2 = e0.add(two.mul(de));

                let eval_tree = |pl: &[Ext4],
                                 pr: &[Ext4],
                                 ql: &[Ext4],
                                 qr: &[Ext4],
                                 eq_eta_n: Ext4,
                                 eq_eta_d: Ext4|
                 -> [Ext4; 4] {
                    let (pl0, pl1) = (pl[2 * idx], pl[2 * idx + 1]);
                    let dpl = pl1.sub(pl0);
                    let pl2 = pl0.add(two.mul(dpl));

                    let (pr0, pr1) = (pr[2 * idx], pr[2 * idx + 1]);
                    let dpr = pr1.sub(pr0);
                    let pr2 = pr0.add(two.mul(dpr));

                    let (ql0, ql1) = (ql[2 * idx], ql[2 * idx + 1]);
                    let dql = ql1.sub(ql0);
                    let ql2 = ql0.add(two.mul(dql));

                    let (qr0, qr1) = (qr[2 * idx], qr[2 * idx + 1]);
                    let dqr = qr1.sub(qr0);
                    let qr2 = qr0.add(two.mul(dqr));

                    let n0 = pl0.mul(qr0).add(pr0.mul(ql0));
                    let d0 = ql0.mul(qr0);
                    let n1 = pl1.mul(qr1).add(pr1.mul(ql1));
                    let d1 = ql1.mul(qr1);
                    let n2 = pl2.mul(qr2).add(pr2.mul(ql2));
                    let d2 = ql2.mul(qr2);
                    let ninf = dpl.mul(dqr).add(dpr.mul(dql));
                    let dinf = dql.mul(dqr);

                    [
                        eq_eta_n.mul(n0).add(eq_eta_d.mul(d0)),
                        eq_eta_n.mul(n1).add(eq_eta_d.mul(d1)),
                        eq_eta_n.mul(n2).add(eq_eta_d.mul(d2)),
                        eq_eta_n.mul(ninf).add(eq_eta_d.mul(dinf)),
                    ]
                };

                let t0 = eval_tree(&p0l, &p0r, &q0l, &q0r, Ext4::ONE, eta1);
                let t1 = eval_tree(&p1l, &p1r, &q1l, &q1r, eta2, eta3);
                [
                    e0.mul(t0[0].add(t1[0])),
                    e1.mul(t0[1].add(t1[1])),
                    e2.mul(t0[2].add(t1[2])),
                    de.mul(t0[3].add(t1[3])),
                ]
            };

            let [p0_acc, p1_acc, p2_acc, pinf_acc] = if h2 >= 2048 {
                (0..h2).into_par_iter().map(eval_idx).reduce(
                    || [Ext4::ZERO; 4],
                    |a, b| {
                        [
                            a[0].add(b[0]),
                            a[1].add(b[1]),
                            a[2].add(b[2]),
                            a[3].add(b[3]),
                        ]
                    },
                )
            } else {
                let mut acc = [Ext4::ZERO; 4];
                for idx in 0..h2 {
                    let x = eval_idx(idx);
                    for k in 0..4 {
                        acc[k] = acc[k].add(x[k]);
                    }
                }
                acc
            };

            let msg = CubicExt4RoundMsg {
                p0: p0_acc,
                p1: p1_acc,
                p2: p2_acc,
                p_inf: pinf_acc,
            };
            tr.absorb_ext4(labels.c[0], msg.p0);
            tr.absorb_ext4(labels.c[1], msg.p1);
            tr.absorb_ext4(labels.c[2], msg.p2);
            tr.absorb_ext4(labels.c[3], msg.p_inf);
            rounds.push(msg);

            let ch = tr.squeeze_ext4(labels.ch, true);
            sum_chals.push(ch);
            eq_cur = fold_ext4(&eq_cur, ch);
            p0l = fold_ext4(&p0l, ch);
            p0r = fold_ext4(&p0r, ch);
            q0l = fold_ext4(&q0l, ch);
            q0r = fold_ext4(&q0r, ch);
            p1l = fold_ext4(&p1l, ch);
            p1r = fold_ext4(&p1r, ch);
            q1l = fold_ext4(&q1l, ch);
            q1r = fold_ext4(&q1r, ch);
        }

        let (p0_lo, p0_hi, q0_lo, q0_hi) = (p0l[0], p0r[0], q0l[0], q0r[0]);
        let (p1_lo, p1_hi, q1_lo, q1_hi) = (p1l[0], p1r[0], q1l[0], q1r[0]);
        tr.absorb_ext4(labels.pq0[0], p0_lo);
        tr.absorb_ext4(labels.pq0[1], p0_hi);
        tr.absorb_ext4(labels.pq0[2], q0_lo);
        tr.absorb_ext4(labels.pq0[3], q0_hi);
        tr.absorb_ext4(labels.pq1[0], p1_lo);
        tr.absorb_ext4(labels.pq1[1], p1_hi);
        tr.absorb_ext4(labels.pq1[2], q1_lo);
        tr.absorb_ext4(labels.pq1[3], q1_hi);

        let r_bit = tr.squeeze_ext4(labels.rbit, true);
        cur_p0 = p0_lo.add(r_bit.mul(p0_hi.sub(p0_lo)));
        cur_q0 = q0_lo.add(r_bit.mul(q0_hi.sub(q0_lo)));
        cur_p1 = p1_lo.add(r_bit.mul(p1_hi.sub(p1_lo)));
        cur_q1 = q1_lo.add(r_bit.mul(q1_hi.sub(q1_lo)));

        let mut next_pt = Vec::with_capacity(step + 1);
        next_pt.push(r_bit);
        next_pt.extend_from_slice(&sum_chals);
        cur_pt = next_pt;

        layer_proofs.push(D1bDualLayerProof {
            rounds,
            p0_lo,
            p0_hi,
            q0_lo,
            q0_hi,
            p1_lo,
            p1_hi,
            q1_lo,
            q1_hi,
        });
    }

    (root_q0, root_q1, layer_proofs, cur_pt)
}

fn verify_dual_fraction_trees_gkr(
    root_q0: Ext4,
    root_q1: Ext4,
    m_wit: usize,
    layers: &[D1bDualLayerProof],
    labels: &DualD1bLabels<'_>,
    tr: &mut CShakeTranscript,
) -> Result<(Vec<Ext4>, Ext4, Ext4, Ext4, Ext4), String> {
    if root_q0.is_zero() || root_q1.is_zero() {
        return Err("D1b root_q == 0 (denominator pole)".to_string());
    }
    if layers.len() != m_wit + 1 {
        return Err("D1b layer count mismatch".to_string());
    }
    tr.absorb_ext4(labels.root_q0, root_q0);
    tr.absorb_ext4(labels.root_q1, root_q1);

    let mut cur_pt: Vec<Ext4> = Vec::new();
    let mut cur_p0 = Ext4::ZERO;
    let mut cur_q0 = root_q0;
    let mut cur_p1 = Ext4::ZERO;
    let mut cur_q1 = root_q1;

    for (step, lyr) in layers.iter().enumerate() {
        if lyr.rounds.len() != step {
            return Err(format!("D1b step {step} round count mismatch"));
        }
        let eta1 = tr.squeeze_ext4(labels.eta1, true);
        let eta2 = tr.squeeze_ext4(labels.eta2, true);
        let eta3 = tr.squeeze_ext4(labels.eta3, true);
        let mut sigma = cur_p0
            .add(eta1.mul(cur_q0))
            .add(eta2.mul(cur_p1))
            .add(eta3.mul(cur_q1));
        let mut sum_chals = Vec::with_capacity(step);

        for (r_idx, msg) in lyr.rounds.iter().enumerate() {
            if msg.p0.add(msg.p1) != sigma {
                return Err(format!(
                    "D1b cubic sumcheck failed at step {step} round {r_idx}"
                ));
            }
            tr.absorb_ext4(labels.c[0], msg.p0);
            tr.absorb_ext4(labels.c[1], msg.p1);
            tr.absorb_ext4(labels.c[2], msg.p2);
            tr.absorb_ext4(labels.c[3], msg.p_inf);
            let ch = tr.squeeze_ext4(labels.ch, true);
            sum_chals.push(ch);
            sigma = eval_cubic_zero_one_two_inf_ext4(msg.p0, msg.p1, msg.p2, msg.p_inf, ch);
        }

        tr.absorb_ext4(labels.pq0[0], lyr.p0_lo);
        tr.absorb_ext4(labels.pq0[1], lyr.p0_hi);
        tr.absorb_ext4(labels.pq0[2], lyr.q0_lo);
        tr.absorb_ext4(labels.pq0[3], lyr.q0_hi);
        tr.absorb_ext4(labels.pq1[0], lyr.p1_lo);
        tr.absorb_ext4(labels.pq1[1], lyr.p1_hi);
        tr.absorb_ext4(labels.pq1[2], lyr.q1_lo);
        tr.absorb_ext4(labels.pq1[3], lyr.q1_hi);

        let eq_eval = crate::ext4::eq_mle_ext4(&cur_pt, &sum_chals);
        let num0 = lyr.p0_lo.mul(lyr.q0_hi).add(lyr.p0_hi.mul(lyr.q0_lo));
        let den0 = lyr.q0_lo.mul(lyr.q0_hi);
        let num1 = lyr.p1_lo.mul(lyr.q1_hi).add(lyr.p1_hi.mul(lyr.q1_lo));
        let den1 = lyr.q1_lo.mul(lyr.q1_hi);
        let comb = num0
            .add(eta1.mul(den0))
            .add(eta2.mul(num1))
            .add(eta3.mul(den1));
        if sigma != eq_eval.mul(comb) {
            return Err(format!("D1b terminal layer check failed at step {step}"));
        }

        let r_bit = tr.squeeze_ext4(labels.rbit, true);
        cur_p0 = lyr.p0_lo.add(r_bit.mul(lyr.p0_hi.sub(lyr.p0_lo)));
        cur_q0 = lyr.q0_lo.add(r_bit.mul(lyr.q0_hi.sub(lyr.q0_lo)));
        cur_p1 = lyr.p1_lo.add(r_bit.mul(lyr.p1_hi.sub(lyr.p1_lo)));
        cur_q1 = lyr.q1_lo.add(r_bit.mul(lyr.q1_hi.sub(lyr.q1_lo)));

        let mut next_pt = Vec::with_capacity(step + 1);
        next_pt.push(r_bit);
        next_pt.extend_from_slice(&sum_chals);
        cur_pt = next_pt;
    }

    Ok((cur_pt, cur_p0, cur_q0, cur_p1, cur_q1))
}

const RANGE_DUAL_LABELS: DualD1bLabels<'static> = DualD1bLabels {
    root_q0: b"d1b_root_q",
    root_q1: b"d1b_root_q1",
    eta1: b"d1b_eta1",
    eta2: b"d1b_eta2",
    eta3: b"d1b_eta3",
    c: [b"d1b_c0", b"d1b_c1", b"d1b_c2", b"d1b_cinf"],
    ch: b"d1b_ch",
    pq0: [b"d1b_p0lo", b"d1b_p0hi", b"d1b_q0lo", b"d1b_q0hi"],
    pq1: [b"d1b_p1lo", b"d1b_p1hi", b"d1b_q1lo", b"d1b_q1hi"],
    rbit: b"d1b_rbit",
};

const PUB_DUAL_LABELS: DualD1bLabels<'static> = DualD1bLabels {
    root_q0: b"d1b_pub_root_q",
    root_q1: b"d1b_pub_root_q1",
    eta1: b"d1b_pub_eta1",
    eta2: b"d1b_pub_eta2",
    eta3: b"d1b_pub_eta3",
    c: [b"d1b_pub_c0", b"d1b_pub_c1", b"d1b_pub_c2", b"d1b_pub_cinf"],
    ch: b"d1b_pub_ch",
    pq0: [
        b"d1b_pub_p0lo",
        b"d1b_pub_p0hi",
        b"d1b_pub_q0lo",
        b"d1b_pub_q0hi",
    ],
    pq1: [
        b"d1b_pub_p1lo",
        b"d1b_pub_p1hi",
        b"d1b_pub_q1lo",
        b"d1b_pub_q1hi",
    ],
    rbit: b"d1b_pub_rbit",
};

/// Prove `forall k, rem_table[k] in [0, 2^m_tab)` via dual-pole (`~2^{-194}` collision bound)
/// `Ext4` projective fraction-tree `D1b` LogUp-GKR! Returns `(proof, leaf_point_m_wit)`.
pub fn prove_d1b_range_ext4(
    rem_table: &[u32],
    mult_table: &[u32],
    m_wit: usize,
    m_tab: usize,
    tr: &mut CShakeTranscript,
) -> (D1bRangeExt4Proof, Vec<Ext4>) {
    let n_wit = 1usize << m_wit;
    let n_tab = 1usize << m_tab;
    assert_eq!(rem_table.len(), n_wit);
    assert_eq!(mult_table.len(), n_tab);

    let alpha0 = squeeze_non_base_ext4_d1b(tr, b"d1b_alpha");
    let alpha1 = squeeze_non_base_ext4_d1b(tr, b"d1b_alpha1");

    let total_leaves = n_wit * 2;
    let mut p0 = vec![Ext4::ZERO; total_leaves];
    let mut q0 = vec![Ext4::ZERO; total_leaves];
    let mut q1 = vec![Ext4::ZERO; total_leaves];

    p0[..n_wit]
        .par_iter_mut()
        .zip(q0[..n_wit].par_iter_mut().zip(q1[..n_wit].par_iter_mut()))
        .enumerate()
        .for_each(|(x, (pd, (qd0, qd1)))| {
            let v = Ext4::from_bb(rem_table[x] % P_U32);
            *pd = Ext4::ONE;
            *qd0 = alpha0.sub(v);
            *qd1 = alpha1.sub(v);
        });
    let mask_tab = n_tab - 1;
    p0[n_wit..]
        .par_iter_mut()
        .zip(q0[n_wit..].par_iter_mut().zip(q1[n_wit..].par_iter_mut()))
        .enumerate()
        .for_each(|(x, (pd, (qd0, qd1)))| {
            if x < n_tab {
                let m_bb = mult_table[x] % P_U32;
                *pd = Ext4::from_bb(if m_bb == 0 { 0 } else { P_U32 - m_bb });
            } else {
                *pd = Ext4::ZERO;
            }
            let tv = Ext4::from_bb((x & mask_tab) as u32);
            *qd0 = alpha0.sub(tv);
            *qd1 = alpha1.sub(tv);
        });
    let p1 = p0.clone();

    let (root_q, root_q1, layer_proofs, cur_pt) =
        prove_dual_fraction_trees_gkr(p0, q0, p1, q1, m_wit, &RANGE_DUAL_LABELS, tr);

    let z_leaf = cur_pt[..m_wit].to_vec();
    let rem_leaf_eval = crate::ext4::mle_eval_bb_at_ext4(rem_table, &z_leaf);
    let mult_leaf_eval = crate::ext4::mle_eval_bb_at_ext4(mult_table, &z_leaf[..m_tab]);
    tr.absorb_ext4(b"d1b_rem_eval", rem_leaf_eval);
    tr.absorb_ext4(b"d1b_mult_eval", mult_leaf_eval);

    (
        D1bRangeExt4Proof {
            m_wit,
            m_tab,
            root_q,
            root_q1,
            layers: layer_proofs,
            rem_leaf_eval,
            mult_leaf_eval,
        },
        z_leaf,
    )
}

/// Standalone dual-pole `D1b` LogUp-GKR verifier! Returns `z_leaf` (`m_wit` `Ext4` coords).
pub fn verify_d1b_range_ext4(
    proof: &D1bRangeExt4Proof,
    tr: &mut CShakeTranscript,
) -> Result<Vec<Ext4>, String> {
    if proof.m_wit == 0 || proof.m_wit > 24 || proof.m_tab == 0 || proof.m_tab > proof.m_wit {
        return Err("invalid D1bRangeExt4Proof dimensions".to_string());
    }
    let alpha0 = squeeze_non_base_ext4_d1b(tr, b"d1b_alpha");
    let alpha1 = squeeze_non_base_ext4_d1b(tr, b"d1b_alpha1");
    let (cur_pt, cur_p0, cur_q0, cur_p1, cur_q1) = verify_dual_fraction_trees_gkr(
        proof.root_q,
        proof.root_q1,
        proof.m_wit,
        &proof.layers,
        &RANGE_DUAL_LABELS,
        tr,
    )?;

    tr.absorb_ext4(b"d1b_rem_eval", proof.rem_leaf_eval);
    tr.absorb_ext4(b"d1b_mult_eval", proof.mult_leaf_eval);

    let z_leaf = &cur_pt[..proof.m_wit];
    let z_side = cur_pt[proof.m_wit];

    let p_wit = Ext4::ONE;
    let mut subdomain_zero_prefix = Ext4::ONE;
    for &zb in &z_leaf[proof.m_tab..] {
        subdomain_zero_prefix = subdomain_zero_prefix.mul(Ext4::ONE.sub(zb));
    }
    let p_tab = subdomain_zero_prefix.mul(proof.mult_leaf_eval).neg();

    let mut iota_tab = Ext4::ZERO;
    for (bit, &zb) in z_leaf[..proof.m_tab].iter().enumerate() {
        iota_tab = iota_tab.add(zb.scale_bb(1u32 << bit));
    }

    let s0 = eq_lin_ext4(z_side, Ext4::ZERO);
    let s1 = eq_lin_ext4(z_side, Ext4::ONE);
    let expected_p = s0.mul(p_wit).add(s1.mul(p_tab));
    let expected_q0 = s0
        .mul(alpha0.sub(proof.rem_leaf_eval))
        .add(s1.mul(alpha0.sub(iota_tab)));
    let expected_q1 = s0
        .mul(alpha1.sub(proof.rem_leaf_eval))
        .add(s1.mul(alpha1.sub(iota_tab)));

    if cur_p0 != expected_p
        || cur_p1 != expected_p
        || cur_q0 != expected_q0
        || cur_q1 != expected_q1
    {
        return Err("D1b leaf witness/table equation mismatch".to_string());
    }

    Ok(z_leaf.to_vec())
}

/// Prove `forall k in [0, 2^m_wit), wit_table[k] in pub_table[0..2^m_tab)` for an arbitrary public
/// lookup table `pub_table` (e.g., the 1,280-entry byte-DFA transition table `(q, b, delta(q, b))`)!
pub fn compute_d1b_public_table_multiplicities(
    wit_table: &[u32],
    pub_table: &[u32],
) -> Result<Vec<u32>, String> {
    assert!(pub_table.len().is_power_of_two());
    let mut val_to_slot = std::collections::HashMap::with_capacity(pub_table.len());
    for (slot, &tv) in pub_table.iter().enumerate() {
        val_to_slot.entry(tv).or_insert(slot);
    }
    let mut mult = vec![0u32; pub_table.len()];
    for (idx, &w) in wit_table.iter().enumerate() {
        let slot = val_to_slot
            .get(&w)
            .ok_or_else(|| format!("witness[{idx}] = {w} not in public table"))?;
        mult[*slot] += 1;
    }
    Ok(mult)
}

pub fn prove_d1b_public_table_ext4(
    wit_table: &[u32],
    pub_table: &[u32],
    mult_table: &[u32],
    tr: &mut CShakeTranscript,
) -> (D1bRangeExt4Proof, Vec<Ext4>) {
    let n_wit = wit_table.len();
    let n_tab = pub_table.len();
    assert!(n_wit.is_power_of_two() && n_tab.is_power_of_two() && n_tab == mult_table.len());
    let m_wit = n_wit.trailing_zeros() as usize;
    let m_tab = n_tab.trailing_zeros() as usize;
    assert!(m_tab <= m_wit, "pad wit_table so m_wit >= m_tab");

    let alpha0 = squeeze_non_base_ext4_d1b(tr, b"d1b_pub_alpha");
    let alpha1 = squeeze_non_base_ext4_d1b(tr, b"d1b_pub_alpha1");
    let total_leaves = n_wit * 2;
    let mut p0 = vec![Ext4::ZERO; total_leaves];
    let mut q0 = vec![Ext4::ZERO; total_leaves];
    let mut q1 = vec![Ext4::ZERO; total_leaves];
    for x in 0..n_wit {
        let v = Ext4::from_bb(wit_table[x] % P_U32);
        p0[x] = Ext4::ONE;
        q0[x] = alpha0.sub(v);
        q1[x] = alpha1.sub(v);
    }
    let mask_tab = n_tab - 1;
    for x in 0..n_wit {
        p0[n_wit + x] = if x < n_tab {
            let m_bb = mult_table[x] % P_U32;
            Ext4::from_bb(if m_bb == 0 { 0 } else { P_U32 - m_bb })
        } else {
            Ext4::ZERO
        };
        let tv = Ext4::from_bb(pub_table[x & mask_tab] % P_U32);
        q0[n_wit + x] = alpha0.sub(tv);
        q1[n_wit + x] = alpha1.sub(tv);
    }
    let p1 = p0.clone();

    let (root_q, root_q1, layer_proofs, cur_pt) =
        prove_dual_fraction_trees_gkr(p0, q0, p1, q1, m_wit, &PUB_DUAL_LABELS, tr);

    let z_leaf = cur_pt[..m_wit].to_vec();
    let rem_leaf_eval = crate::ext4::mle_eval_bb_at_ext4(wit_table, &z_leaf);
    let mult_leaf_eval = crate::ext4::mle_eval_bb_at_ext4(mult_table, &z_leaf[..m_tab]);
    tr.absorb_ext4(b"d1b_pub_wit_ev", rem_leaf_eval);
    tr.absorb_ext4(b"d1b_pub_mult_ev", mult_leaf_eval);

    (
        D1bRangeExt4Proof {
            m_wit,
            m_tab,
            root_q,
            root_q1,
            layers: layer_proofs,
            rem_leaf_eval,
            mult_leaf_eval,
        },
        z_leaf,
    )
}

pub fn verify_d1b_public_table_ext4(
    pub_table: &[u32],
    proof: &D1bRangeExt4Proof,
    tr: &mut CShakeTranscript,
) -> Result<Vec<Ext4>, String> {
    if proof.m_wit == 0 || proof.m_wit > 24 || proof.m_tab == 0 || proof.m_tab > proof.m_wit {
        return Err("invalid D1bRangeExt4Proof dimensions".to_string());
    }
    if !pub_table.len().is_power_of_two() || pub_table.len() != (1usize << proof.m_tab) {
        return Err("public table size mismatch".to_string());
    }
    let alpha0 = squeeze_non_base_ext4_d1b(tr, b"d1b_pub_alpha");
    let alpha1 = squeeze_non_base_ext4_d1b(tr, b"d1b_pub_alpha1");
    let (cur_pt, cur_p0, cur_q0, cur_p1, cur_q1) = verify_dual_fraction_trees_gkr(
        proof.root_q,
        proof.root_q1,
        proof.m_wit,
        &proof.layers,
        &PUB_DUAL_LABELS,
        tr,
    )?;

    tr.absorb_ext4(b"d1b_pub_wit_ev", proof.rem_leaf_eval);
    tr.absorb_ext4(b"d1b_pub_mult_ev", proof.mult_leaf_eval);

    let z_leaf = &cur_pt[..proof.m_wit];
    let z_side = cur_pt[proof.m_wit];
    let mut subdomain_zero_prefix = Ext4::ONE;
    for &zb in &z_leaf[proof.m_tab..] {
        subdomain_zero_prefix = subdomain_zero_prefix.mul(Ext4::ONE.sub(zb));
    }
    let p_tab = subdomain_zero_prefix.mul(proof.mult_leaf_eval).neg();
    let pub_tab_eval = crate::ext4::mle_eval_bb_at_ext4(pub_table, &z_leaf[..proof.m_tab]);

    let s0 = eq_lin_ext4(z_side, Ext4::ZERO);
    let s1 = eq_lin_ext4(z_side, Ext4::ONE);
    let expected_p = s0.add(s1.mul(p_tab));
    let expected_q0 = s0
        .mul(alpha0.sub(proof.rem_leaf_eval))
        .add(s1.mul(alpha0.sub(pub_tab_eval)));
    let expected_q1 = s0
        .mul(alpha1.sub(proof.rem_leaf_eval))
        .add(s1.mul(alpha1.sub(pub_tab_eval)));
    if cur_p0 != expected_p
        || cur_p1 != expected_p
        || cur_q0 != expected_q0
        || cur_q1 != expected_q1
    {
        return Err("D1b public-table leaf check failed".to_string());
    }
    Ok(z_leaf.to_vec())
}

// ===========================================================================
// §4. `124`-Bit `Ext4` Delayed Block-Bind (`b -> j -> k`) + 7-Bucket 0-Mul E2M1 Horner
// ===========================================================================

/// Zero-multiplication 7-bucket E2M1 Horner dot product over `Ext4` (`pure additions & subtractions`, `0` muls!).
#[inline]
pub fn e2m1_horner_dot_ext4(q_nibbles: &[u8], vec: &[Ext4]) -> Ext4 {
    debug_assert_eq!(q_nibbles.len(), vec.len());
    let mut b = [Ext4::ZERO; 8];
    for (&nib, &v) in q_nibbles.iter().zip(vec.iter()) {
        let mag = (nib & 7) as usize;
        if mag != 0 {
            if (nib & 8) == 0 {
                b[mag] = b[mag].add(v);
            } else {
                b[mag] = b[mag].sub(v);
            }
        }
    }
    let c8 = b[6].add(b[7]);
    let c4 = b[4].add(b[5]).add(b[7]);
    let c2 = b[2].add(b[3]).add(b[5]);
    let c1 = b[1].add(b[3]);
    let d8 = c8.add(c8).add(c4);
    let d4 = d8.add(d8).add(c2);
    d4.add(d4).add(c1)
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct CubicZeroTwoInfExt4Msg {
    pub p0: Ext4,
    pub p2: Ext4,
    pub p_inf: Ext4,
}

impl CubicZeroTwoInfExt4Msg {
    pub fn write_to(&self, out: &mut Vec<u8>) {
        out.extend_from_slice(&self.p0.to_bytes());
        out.extend_from_slice(&self.p2.to_bytes());
        out.extend_from_slice(&self.p_inf.to_bytes());
    }

    pub fn read_from(cur: &mut ByteCursor) -> Result<Self, String> {
        Ok(Self {
            p0: cur.read_ext4()?,
            p2: cur.read_ext4()?,
            p_inf: cur.read_ext4()?,
        })
    }
}

/// Complete `124`-bit `Ext4` transcript for `Y_raw[i, j] = sum_{k, b} X[i, k, b] · Q_e2m1[j, k, b] · S[j, k]`
/// (`b -> j -> k`, `l_0 = 5`, `0` multiplications on `Q_nibbles`!).
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Mxfp4DelayedBjkExt4Proof {
    pub claim: Ext4,
    pub log_j: usize,
    pub log_k: usize,
    pub b_rounds: [[Ext4; 2]; 5],
    pub j_rounds: Vec<GruenRoundExt4Msg>,
    pub k_rounds: Vec<CubicZeroTwoInfExt4Msg>,
    /// Terminal evaluations `(X̂(r_i, c_b, c_k), Q̂(c_b, c_j, c_k), Ŝ(c_j, c_k))`.
    pub finals: (Ext4, Ext4, Ext4),
}

impl Mxfp4DelayedBjkExt4Proof {
    pub fn write_to(&self, out: &mut Vec<u8>) {
        out.extend_from_slice(&self.claim.to_bytes());
        out.push(self.log_j as u8);
        out.push(self.log_k as u8);
        for br in &self.b_rounds {
            out.extend_from_slice(&br[0].to_bytes());
            out.extend_from_slice(&br[1].to_bytes());
        }
        for jr in &self.j_rounds {
            jr.write_to(out);
        }
        for kr in &self.k_rounds {
            kr.write_to(out);
        }
        out.extend_from_slice(&self.finals.0.to_bytes());
        out.extend_from_slice(&self.finals.1.to_bytes());
        out.extend_from_slice(&self.finals.2.to_bytes());
    }

    pub fn read_from(cur: &mut ByteCursor) -> Result<Self, String> {
        let claim = cur.read_ext4()?;
        let log_j = cur.read_u8()? as usize;
        let log_k = cur.read_u8()? as usize;
        if log_j == 0 || log_j > 20 || log_k == 0 || log_k > 16 {
            return Err("invalid Mxfp4DelayedBjkExt4Proof dimensions".to_string());
        }
        let mut b_rounds = [[Ext4::ZERO; 2]; 5];
        for br in &mut b_rounds {
            br[0] = cur.read_ext4()?;
            br[1] = cur.read_ext4()?;
        }
        let mut j_rounds = Vec::with_capacity(log_j);
        for _ in 0..log_j {
            j_rounds.push(GruenRoundExt4Msg::read_from(cur)?);
        }
        let mut k_rounds = Vec::with_capacity(log_k);
        for _ in 0..log_k {
            k_rounds.push(CubicZeroTwoInfExt4Msg::read_from(cur)?);
        }
        let fx = cur.read_ext4()?;
        let fq = cur.read_ext4()?;
        let fs = cur.read_ext4()?;
        Ok(Self {
            claim,
            log_j,
            log_k,
            b_rounds,
            j_rounds,
            k_rounds,
            finals: (fx, fq, fs),
        })
    }
}

pub struct Mxfp4SolvedChallenges {
    pub chals_b: [Ext4; 5],
    pub chals_j: Vec<Ext4>,
    pub chals_k: Vec<Ext4>,
}

/// Multithreaded (`rayon`) `124`-bit `Ext4` MXFP4 delayed-bind 0-mul E2M1 Horner prover (`b -> j -> k`).
pub fn prove_mxfp4_delayed_bjk_horner_ext4(
    x_ri: &[Ext4],
    q_nibbles: &[u8],
    s_scale: &[u32],
    log_j: usize,
    log_k: usize,
    r_j: &[Ext4],
    tr: &mut CShakeTranscript,
) -> (Mxfp4DelayedBjkExt4Proof, Mxfp4SolvedChallenges) {
    let j_len = 1usize << log_j;
    let k_len = 1usize << log_k;
    assert_eq!(x_ri.len(), k_len * 32);
    assert_eq!(q_nibbles.len(), j_len * k_len * 32);
    assert_eq!(s_scale.len(), j_len * k_len);
    assert_eq!(r_j.len(), log_j);

    // Step 1: `E_jk[j, k] = eq(r_j, j) · S[j, k]` (`4` base muls per `S[j, k]`, `32×` smaller than `Q`!)
    let eq_j = build_eq_table_lsb_ext4(r_j);
    let mut e_jk = vec![Ext4::ZERO; j_len * k_len];
    e_jk.par_chunks_mut(k_len)
        .enumerate()
        .for_each(|(j, row_dst)| {
            let ej = eq_j[j];
            let s_row = &s_scale[j * k_len..(j + 1) * k_len];
            for k in 0..k_len {
                row_dst[k] = ej.scale_bb(s_row[k]);
            }
        });

    // Step 2: Collapse `M[k, b] = sum_j E_jk[j, k] · Q[j, k, b]` via 7-bucket 0-mul E2M1 Horner in `rayon` parallel over `k`!
    let mut m_kb = vec![Ext4::ZERO; k_len * 32];
    m_kb.par_chunks_mut(32).enumerate().for_each(|(k, m_row)| {
        let mut buckets = [[Ext4::ZERO; 8]; 32];
        for j in 0..j_len {
            let ejk = e_jk[j * k_len + k];
            let q_blk = &q_nibbles[(j * k_len + k) * 32..(j * k_len + k + 1) * 32];
            for b in 0..32 {
                let nib = q_blk[b];
                let mag = (nib & 7) as usize;
                if mag != 0 {
                    if (nib & 8) == 0 {
                        buckets[b][mag] = buckets[b][mag].add(ejk);
                    } else {
                        buckets[b][mag] = buckets[b][mag].sub(ejk);
                    }
                }
            }
        }
        for b in 0..32 {
            let bk = &buckets[b];
            let c8 = bk[6].add(bk[7]);
            let c4 = bk[4].add(bk[5]).add(bk[7]);
            let c2 = bk[2].add(bk[3]).add(bk[5]);
            let c1 = bk[1].add(bk[3]);
            let d8 = c8.add(c8).add(c4);
            let d4 = d8.add(d8).add(c2);
            m_row[b] = d4.add(d4).add(c1);
        }
    });
    drop(e_jk);

    let mut claim = Ext4::ZERO;
    for idx in 0..(k_len * 32) {
        claim = claim.add(x_ri[idx].mul(m_kb[idx]));
    }
    tr.absorb_ext4(b"mxfp4_claim", claim);
    tr.absorb_ext4_slice(b"mxfp4_rj", r_j);

    // Step 3: 5 quadratic `b`-rounds on tiny `(K * 32)` `Ext4` buffers!
    let mut x_cur = x_ri.to_vec();
    let mut m_cur = m_kb;
    let mut b_rounds = [[Ext4::ZERO; 2]; 5];
    let mut chals_b = [Ext4::ZERO; 5];
    for r in 0..5 {
        let half = x_cur.len() / 2;
        let mut q0 = Ext4::ZERO;
        let mut q_inf = Ext4::ZERO;
        for idx in 0..half {
            let x0 = x_cur[2 * idx];
            let x1 = x_cur[2 * idx + 1];
            let m0 = m_cur[2 * idx];
            let m1 = m_cur[2 * idx + 1];
            q0 = q0.add(x0.mul(m0));
            q_inf = q_inf.add(x1.sub(x0).mul(m1.sub(m0)));
        }
        b_rounds[r] = [q0, q_inf];
        tr.absorb_ext4(b"mxfp4_b_q0", q0);
        tr.absorb_ext4(b"mxfp4_b_qinf", q_inf);
        let ch = tr.squeeze_ext4(b"mxfp4_ch_b", true);
        chals_b[r] = ch;
        x_cur = fold_ext4(&x_cur, ch);
        m_cur = fold_ext4(&m_cur, ch);
    }
    let x5 = x_cur; // length `k_len`

    // Step 4: Bind `Q^{(5)}[k, j]` (`j` at LSB stride 1, `k` at high bits) via 0-mul E2M1 Horner in `rayon` parallel!
    let eq_b = build_eq_table_lsb_ext4(&chals_b);
    let mut q_kj = vec![Ext4::ZERO; k_len * j_len];
    let mut s_kj = vec![Ext4::ZERO; k_len * j_len];
    q_kj.par_chunks_mut(j_len)
        .zip(s_kj.par_chunks_mut(j_len))
        .enumerate()
        .for_each(|(k, (q_row, s_row))| {
            for j in 0..j_len {
                let q_blk = &q_nibbles[(j * k_len + k) * 32..(j * k_len + k + 1) * 32];
                q_row[j] = e2m1_horner_dot_ext4(q_blk, &eq_b);
                s_row[j] = Ext4::from_bb(s_scale[j * k_len + k]);
            }
        });

    // Step 5: `log_j` Gruen Mode-2 quadratic rounds on `j` (`0` prover inversions!).
    let suf_j = build_eq_suffix_tables_ext4(r_j);
    let mut j_rounds = Vec::with_capacity(log_j);
    let mut chals_j = Vec::with_capacity(log_j);
    for u in 0..log_j {
        let suf = &suf_j[log_j - 1 - u];
        let rem_j = suf.len();
        let stride_k = rem_j * 2;
        let mut q0_by_j = vec![Ext4::ZERO; rem_j];
        let mut qinf_by_j = vec![Ext4::ZERO; rem_j];
        let mut q1_by_j = vec![Ext4::ZERO; rem_j];

        for (k, &xk) in x5.iter().enumerate() {
            let base = k * stride_k;
            for jr in 0..rem_j {
                let idx0 = base + 2 * jr;
                let qv0 = q_kj[idx0];
                let qv1 = q_kj[idx0 + 1];
                let sv0 = s_kj[idx0];
                let sv1 = s_kj[idx0 + 1];
                q0_by_j[jr] = q0_by_j[jr].add(xk.mul(qv0.mul(sv0)));
                qinf_by_j[jr] = qinf_by_j[jr].add(xk.mul(qv1.sub(qv0).mul(sv1.sub(sv0))));
                q1_by_j[jr] = q1_by_j[jr].add(xk.mul(qv1.mul(sv1)));
            }
        }
        let mut q0 = Ext4::ZERO;
        let mut q_inf = Ext4::ZERO;
        let mut q1 = Ext4::ZERO;
        for jr in 0..rem_j {
            let w = suf[jr];
            q0 = q0.add(w.mul(q0_by_j[jr]));
            q_inf = q_inf.add(w.mul(qinf_by_j[jr]));
            q1 = q1.add(w.mul(q1_by_j[jr]));
        }

        let msg = if r_j[u].is_zero() {
            tr.absorb_ext4(b"mxfp4_j_q0", q0);
            tr.absorb_ext4(b"mxfp4_j_qinf", q_inf);
            tr.absorb_ext4(b"mxfp4_j_q1fb", q1);
            GruenRoundExt4Msg::ZeroEqFallback { q0, q_inf, q1 }
        } else {
            tr.absorb_ext4(b"mxfp4_j_q0", q0);
            tr.absorb_ext4(b"mxfp4_j_qinf", q_inf);
            GruenRoundExt4Msg::TwoPoint { q0, q_inf }
        };
        j_rounds.push(msg);
        let ch = tr.squeeze_ext4(b"mxfp4_ch_j", true);
        chals_j.push(ch);
        q_kj = fold_ext4(&q_kj, ch);
        s_kj = fold_ext4(&s_kj, ch);
    }

    // Step 6: `log_k` cubic `{p(0), p(2), p(∞)}` rounds over `k` (`x5`, `q_kj`, `s_kj` each have length `k_len`!).
    let mut x_k = x5;
    let mut q_k = q_kj;
    let mut s_k = s_kj;
    let mut k_rounds = Vec::with_capacity(log_k);
    let mut chals_k = Vec::with_capacity(log_k);
    let two = Ext4::from_bb(2);

    for _v in 0..log_k {
        let half = x_k.len() / 2;
        let mut p0 = Ext4::ZERO;
        let mut p2 = Ext4::ZERO;
        let mut p_inf = Ext4::ZERO;
        for idx in 0..half {
            let x0 = x_k[2 * idx];
            let dx = x_k[2 * idx + 1].sub(x0);
            let x2 = x0.add(two.mul(dx));

            let q0 = q_k[2 * idx];
            let dq = q_k[2 * idx + 1].sub(q0);
            let q2 = q0.add(two.mul(dq));

            let s0 = s_k[2 * idx];
            let ds = s_k[2 * idx + 1].sub(s0);
            let s2 = s0.add(two.mul(ds));

            p0 = p0.add(x0.mul(q0).mul(s0));
            p2 = p2.add(x2.mul(q2).mul(s2));
            p_inf = p_inf.add(dx.mul(dq).mul(ds));
        }
        let msg = CubicZeroTwoInfExt4Msg { p0, p2, p_inf };
        tr.absorb_ext4(b"mxfp4_k_p0", msg.p0);
        tr.absorb_ext4(b"mxfp4_k_p2", msg.p2);
        tr.absorb_ext4(b"mxfp4_k_pinf", msg.p_inf);
        k_rounds.push(msg);

        let ch = tr.squeeze_ext4(b"mxfp4_ch_k", true);
        chals_k.push(ch);
        x_k = fold_ext4(&x_k, ch);
        q_k = fold_ext4(&q_k, ch);
        s_k = fold_ext4(&s_k, ch);
    }

    let finals = (x_k[0], q_k[0], s_k[0]);
    tr.absorb_ext4(b"mxfp4_fx", finals.0);
    tr.absorb_ext4(b"mxfp4_fq", finals.1);
    tr.absorb_ext4(b"mxfp4_fs", finals.2);

    (
        Mxfp4DelayedBjkExt4Proof {
            claim,
            log_j,
            log_k,
            b_rounds,
            j_rounds,
            k_rounds,
            finals,
        },
        Mxfp4SolvedChallenges {
            chals_b,
            chals_j,
            chals_k,
        },
    )
}

/// Fail-closed `124`-bit `Ext4` verifier for `Mxfp4DelayedBjkExt4Proof`.
pub fn verify_mxfp4_delayed_bjk_horner_ext4(
    expected_claim: Ext4,
    r_j: &[Ext4],
    proof: &Mxfp4DelayedBjkExt4Proof,
    tr: &mut CShakeTranscript,
) -> Result<Mxfp4SolvedChallenges, String> {
    if proof.claim != expected_claim {
        return Err("MXFP4 delayed-bind claim mismatch".to_string());
    }
    if r_j.len() != proof.log_j
        || proof.j_rounds.len() != proof.log_j
        || proof.k_rounds.len() != proof.log_k
    {
        return Err("MXFP4 delayed-bind round length mismatch".to_string());
    }

    tr.absorb_ext4(b"mxfp4_claim", proof.claim);
    tr.absorb_ext4_slice(b"mxfp4_rj", r_j);

    let mut sigma = proof.claim;
    let mut chals_b = [Ext4::ZERO; 5];
    for (&[q0, q_inf], dst) in proof.b_rounds.iter().zip(chals_b.iter_mut()) {
        tr.absorb_ext4(b"mxfp4_b_q0", q0);
        tr.absorb_ext4(b"mxfp4_b_qinf", q_inf);
        let ch = tr.squeeze_ext4(b"mxfp4_ch_b", true);
        *dst = ch;
        let q1 = sigma.sub(q0);
        sigma = eval_quad_zero_one_inf_ext4(q0, q1, q_inf, ch);
    }

    let mut chals_j = Vec::with_capacity(proof.log_j);
    for (u, (&r, &j_round)) in r_j.iter().zip(proof.j_rounds.iter()).enumerate() {
        if r.is_zero() {
            match j_round {
                GruenRoundExt4Msg::ZeroEqFallback { q0, q_inf, q1 } => {
                    if q0 != sigma {
                        return Err(format!("MXFP4 j-round {u} ZeroEqFallback q0 != sigma"));
                    }
                    tr.absorb_ext4(b"mxfp4_j_q0", q0);
                    tr.absorb_ext4(b"mxfp4_j_qinf", q_inf);
                    tr.absorb_ext4(b"mxfp4_j_q1fb", q1);
                    let ch = tr.squeeze_ext4(b"mxfp4_ch_j", true);
                    chals_j.push(ch);
                    sigma = eval_quad_zero_one_inf_ext4(q0, q1, q_inf, ch);
                }
                GruenRoundExt4Msg::TwoPoint { .. } => {
                    return Err(format!("MXFP4 j-round {u} expected ZeroEqFallback"))
                }
            }
        } else {
            match proof.j_rounds[u] {
                GruenRoundExt4Msg::TwoPoint { q0, q_inf } => {
                    tr.absorb_ext4(b"mxfp4_j_q0", q0);
                    tr.absorb_ext4(b"mxfp4_j_qinf", q_inf);
                    let ch = tr.squeeze_ext4(b"mxfp4_ch_j", true);
                    chals_j.push(ch);
                    let r_inv = r.inv().ok_or_else(|| "nonzero r failed inv".to_string())?;
                    let q1 = r_inv.mul(sigma.sub(Ext4::ONE.sub(r).mul(q0)));
                    sigma = eval_quad_zero_one_inf_ext4(q0, q1, q_inf, ch);
                }
                GruenRoundExt4Msg::ZeroEqFallback { .. } => {
                    return Err(format!("MXFP4 j-round {u} unexpected ZeroEqFallback"))
                }
            }
        }
    }

    let mut chals_k = Vec::with_capacity(proof.log_k);
    for msg in &proof.k_rounds {
        tr.absorb_ext4(b"mxfp4_k_p0", msg.p0);
        tr.absorb_ext4(b"mxfp4_k_p2", msg.p2);
        tr.absorb_ext4(b"mxfp4_k_pinf", msg.p_inf);
        let ch = tr.squeeze_ext4(b"mxfp4_ch_k", true);
        chals_k.push(ch);
        let p1 = sigma.sub(msg.p0);
        sigma = eval_cubic_zero_one_two_inf_ext4(msg.p0, p1, msg.p2, msg.p_inf, ch);
    }

    let (fx, fq, fs) = proof.finals;
    tr.absorb_ext4(b"mxfp4_fx", fx);
    tr.absorb_ext4(b"mxfp4_fq", fq);
    tr.absorb_ext4(b"mxfp4_fs", fs);

    if sigma != fx.mul(fq).mul(fs) {
        return Err("MXFP4 delayed-bind terminal sigma != fx * fq * fs".to_string());
    }

    let _ = (badd(0, 0), bsub(0, 0), fold_bb_to_ext4, P);
    Ok(Mxfp4SolvedChallenges {
        chals_b,
        chals_j,
        chals_k,
    })
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::ext4::mle_eval_bb_at_ext4;
    use crate::safetensors_mmap::decode_e2m1_x2_bb;

    #[test]
    fn test_d1b_range_and_mxfp4_horner_ext4() {
        // 1. Test D1b range proof on 2^10 witnesses in [0, 2^6)
        let m_wit = 10usize;
        let m_tab = 6usize;
        let rem: Vec<u32> = (0..(1usize << m_wit))
            .map(|i| (i * 13 + 7) as u32 & 63)
            .collect();
        let mult = compute_d1b_multiplicities(&rem, m_tab).unwrap();

        let mut p_tr = CShakeTranscript::new(b"d1b-test");
        let (pf, z_leaf) = prove_d1b_range_ext4(&rem, &mult, m_wit, m_tab, &mut p_tr);
        let mut wire = Vec::new();
        pf.write_to(&mut wire);
        let mut cur = ByteCursor::new(&wire);
        let pf_dec = D1bRangeExt4Proof::read_from(&mut cur).expect("D1b read_from");
        assert_eq!(cur.remaining(), 0);
        assert_eq!(pf_dec, pf);

        let mut v_tr = CShakeTranscript::new(b"d1b-test");
        let z_ver = verify_d1b_range_ext4(&pf_dec, &mut v_tr).expect("D1b verify");
        assert_eq!(z_leaf, z_ver);

        // Falsifiers on dual-pole D1b (`root_q == 0`, `root_q1 == 0`, forged `rem_leaf_eval`, public-table):
        let mut bad0 = pf.clone();
        bad0.root_q = Ext4::ZERO;
        assert!(verify_d1b_range_ext4(&bad0, &mut CShakeTranscript::new(b"d1b-test")).is_err());
        let mut bad1 = pf.clone();
        bad1.root_q1 = Ext4::ZERO;
        assert!(verify_d1b_range_ext4(&bad1, &mut CShakeTranscript::new(b"d1b-test")).is_err());
        let mut bad_ev = pf.clone();
        bad_ev.rem_leaf_eval = bad_ev.rem_leaf_eval.add(Ext4::ONE);
        assert!(verify_d1b_range_ext4(&bad_ev, &mut CShakeTranscript::new(b"d1b-test")).is_err());

        let pub_tab: Vec<u32> = (0..(1usize << m_tab))
            .map(|t| (t * 97 + 5) as u32)
            .collect();
        let wit_pub: Vec<u32> = rem.iter().map(|&idx| pub_tab[idx as usize]).collect();
        let mult_pub = compute_d1b_public_table_multiplicities(&wit_pub, &pub_tab).unwrap();
        let mut ptr_pub = CShakeTranscript::new(b"d1b-pub-test");
        let (pf_pub, z_pub) =
            prove_d1b_public_table_ext4(&wit_pub, &pub_tab, &mult_pub, &mut ptr_pub);
        let mut vtr_pub = CShakeTranscript::new(b"d1b-pub-test");
        let z_pub_v =
            verify_d1b_public_table_ext4(&pub_tab, &pf_pub, &mut vtr_pub).expect("D1b pub verify");
        assert_eq!(z_pub, z_pub_v);

        // 2. Test MXFP4 delayed-bind 0-mul E2M1 Horner with interior r_j[1] == 0 fallback!
        let log_j = 4usize;
        let log_k = 3usize;
        let j_len = 1usize << log_j;
        let k_len = 1usize << log_k;
        let mut rng_tr = CShakeTranscript::new(b"mxfp4-gen");
        let x_ri = rng_tr.squeeze_ext4_vec(b"x", k_len * 32, true);
        let q_nibbles: Vec<u8> = (0..(j_len * k_len * 32))
            .map(|i| ((i * 7 + 3) & 15) as u8)
            .collect();
        let s_scale: Vec<u32> = (0..(j_len * k_len))
            .map(|i| ((i * 29 + 1) % 1024) as u32)
            .collect();
        let mut r_j = rng_tr.squeeze_ext4_vec(b"rj", log_j, true);
        r_j[1] = Ext4::ZERO; // Force interior ZeroEqFallback!

        let mut p_tr2 = CShakeTranscript::new(b"mxfp4-test");
        let (mpf, solved) = prove_mxfp4_delayed_bjk_horner_ext4(
            &x_ri, &q_nibbles, &s_scale, log_j, log_k, &r_j, &mut p_tr2,
        );
        let mut v_tr2 = CShakeTranscript::new(b"mxfp4-test");
        let ver_solved = verify_mxfp4_delayed_bjk_horner_ext4(mpf.claim, &r_j, &mpf, &mut v_tr2)
            .expect("mxfp4 verify");
        assert_eq!(solved.chals_b, ver_solved.chals_b);

        // Verify terminal Q̂(c_b, c_j, c_k) matches `to_bb_table_lsb_bjk` layout!
        let mut q_lsb_bjk = vec![0u32; j_len * k_len * 32];
        for j in 0..j_len {
            for k in 0..k_len {
                for b in 0..32 {
                    q_lsb_bjk[(k * j_len + j) * 32 + b] =
                        decode_e2m1_x2_bb(q_nibbles[(j * k_len + k) * 32 + b]);
                }
            }
        }
        let mut pt_q = Vec::new();
        pt_q.extend_from_slice(&solved.chals_b);
        pt_q.extend_from_slice(&solved.chals_j);
        pt_q.extend_from_slice(&solved.chals_k);
        assert_eq!(mpf.finals.1, mle_eval_bb_at_ext4(&q_lsb_bjk, &pt_q));
    }
}
