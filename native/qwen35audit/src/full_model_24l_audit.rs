#![deny(warnings)]
//! Full 24-Layer End-to-End Cryptographic Audit (`Full24LayerQwen35Receipt`) of Real Pretrained
//! `Qwen/Qwen3.5-0.8B-Base` (`18` Gated-DeltaNet + `6` Full-Attention GQA + `24` SwiGLU MLPs +
//! `48` Layer RMSNorms + `embed_tokens` + `final_norm` + `248,320`-Vocab Tied `lm_head` Argmax)
//! over `BabyBear Ext10` (`X^{10} - 11`, `|Ext10| ≈ 2^{309.069}`), 50-byte (`400`-bit) `cSHAKE256`
//! Merkle commitments, 32-byte (`256`-bit) tree nonces & Stage-0 leaf salts, Lockstep 13-Tree `D1b`
//! LogUp-GKR, Lockstep 64-Job `GMaskExt10` `BlindedEinSum`, and Progressive Shift-Batched
//! Johnson-Radius WHIR (`>= 265`-bit composed RBR, `>= 128`-bit `[CDHZ25]` QROM, `< 512` rounds).

use crate::agent_runner::QwenBpeTokenizer;
use crate::bpe_bridge::{QwenBpeRom, QWEN_DEFINED_TOKENS, QWEN_VOCAB_SIZE};
use crate::ext10::{
    build_eq_table_lsb_ext10, build_merkle_tree50, cshake256_50, dot_ext10_bb, eq_lin_ext10,
    eq_mle_ext10, eval_poly_ext10, fold_ext10, mle_eval_bb_at_ext10, pack_ext10_slice,
    read_digest50, read_ext10_raw, unpack_ext10_slice, Digest400, Ext10, Ext10Transcript,
    MerkleMultiProof50,
};
use crate::ext4::{
    badd, bb_from_i64, bmul, bsub, os_random_seed_32, ByteCursor, CShakeRng, INV2_BB, P, P_U32,
};
use crate::gruen_ext4::compute_d1b_multiplicities;
use crate::safetensors_mmap::{MmapSafetensors, QWEN35_SAFETENSORS_FILE, QWEN35_TOKENIZER_FILE};
use crate::whir_ext10_24l::{
    canonical_coset_shift_bb_26, open_online_whir_batch_24l, prove_d1b_lockstep_batch_ext10,
    prove_lockstep_einsum_batch_ext10, prove_progressive_whir_cascade,
    replay_lockstep_einsum_transcript_ext10, verify_d1b_lockstep_batch_ext10,
    verify_online_whir_batch_24l, verify_precomputed_einsum_ext10, verify_progressive_whir_cascade,
    BlindedEinSumExt10Proof, D1bProverTask, D1bRangeExt10Proof, D1bVerifierSpec, EinSumProverInput,
    GMaskExt10, GMaskSpecExt10, JointLinearClaimExt10, JointOnlineCommittedBatchExt10,
    LinearTermExt10, PackedNttPlanBb, ProgressiveCascadeDomains, SolvedEinSumExt10,
    WhirBatchOpeningProofExt10, WhirCascadeLevelProofExt10, WhirExt10MatrixShape,
    ONLINE_WHIR_STAGES, PUBLIC_WEIGHT_WHIR_STAGES, PUB_W_FOLD_LEAF_DOM_50, PUB_W_FOLD_NODE_DOM_50,
    PUB_W_S0_LEAF_DOM_50, PUB_W_S0_NODE_DOM_50,
};
pub use crate::whir_ext10_24l::{
    compute_full_24l_composed_soundness, Full24LSoundnessSummary, DIGEST_MILLIBITS,
    FIELD_MILLIBITS, QROM_MERKLE_CONST, QROM_RBR_CONST, QROM_ROUND_SLACK,
};
use crate::whir_ext4::{pack_bb_31b, unpack_bb_31b, SubtableMeta};
use rayon::prelude::*;
use std::collections::{BTreeMap, HashMap};
use std::ops::{Add, Mul, Neg, Sub};
use std::path::Path;
use std::sync::OnceLock;

// ================================================================================================
// §1. Architectural Constants, Fixed-Point Scales, & `< P/2` Wrap-Freedom Invariants
// ================================================================================================

pub const FULL_24L_MAGIC: &[u8; 8] = b"QW35F24X";
pub const FULL_24L_SEQ_LEN: usize = 16;
pub const LOG_SEQ: usize = 4;
pub const NUM_LAYERS: usize = 24;
pub const LAYERS_PAD: usize = 32;
pub const LOG_LAYERS_PAD: usize = 5;
pub const NUM_GDN_LAYERS: usize = 18;
pub const GDN_PAD: usize = 32;
pub const LOG_GDN_PAD: usize = 5;
pub const NUM_GQA_LAYERS: usize = 6;
pub const GQA_PAD: usize = 8;
pub const LOG_GQA_PAD: usize = 3;

pub const D_MODEL: usize = 1024;
pub const LOG_D_MODEL: usize = 10;
pub const D_FF: usize = 3584;
pub const D_FF_PAD: usize = 4096;
pub const LOG_D_FF_PAD: usize = 12;
pub const VOCAB_SIZE: usize = QWEN_VOCAB_SIZE; // 248,320
pub const VOCAB_PAD: usize = 1 << 18; // 262,144
pub const LOG_VOCAB_PAD: usize = 18;

pub const GDN_H: usize = 16;
pub const LOG_GDN_H: usize = 4;
pub const GDN_D: usize = 128;
pub const LOG_GDN_D: usize = 7;
pub const GDN_QKV_DIM: usize = 6144;
pub const GDN_QKV_PAD: usize = 8192;
pub const LOG_GDN_QKV_PAD: usize = 13;

pub const GQA_HQ: usize = 8;
pub const LOG_GQA_HQ: usize = 3;
pub const GQA_HKV: usize = 2;
pub const LOG_GQA_HKV: usize = 1;
pub const GQA_DH: usize = 256;
pub const LOG_GQA_DH: usize = 8;
pub const GQA_ROT_DIM: usize = 64;

pub const GDN_LAYER_INDICES: [usize; NUM_GDN_LAYERS] = [
    0, 1, 2, 4, 5, 6, 8, 9, 10, 12, 13, 14, 16, 17, 18, 20, 21, 22,
];
pub const GQA_LAYER_INDICES: [usize; NUM_GQA_LAYERS] = [3, 7, 11, 15, 19, 23];

pub const S_RES: i64 = 2048;
pub const S_ACT: i64 = 256;
pub const S_SW: i64 = 128;
pub const S_W: i64 = 512;
pub const MAX_ALLOWED_ROW_L1: u32 = 44_000;
pub const MAX_ALLOWED_CONV_L1: u32 = 8_192;
pub const MAX_ALLOWED_GAIN_ABS: u32 = 8_192;
pub const MAX_ALLOWED_GDN_QK_GAIN: u32 = 128;
pub const MAX_ALLOWED_SCALAR_ABS: u32 = 8_192;

/// Stage-0 Johnson-radius query count for online 4-matrix joint WHIR (`blow_0 = 8 -> 64 -> 256 -> 256`).
pub const ONLINE_WHIR_T_QUERIES: usize = ONLINE_WHIR_STAGES[0].2;
/// Stage-0 Johnson-radius query count for public weight WHIR (`blow_0 = 4 -> 64 -> 256 -> 256`).
pub const PUBLIC_WEIGHT_T_QUERIES: usize = PUBLIC_WEIGHT_WHIR_STAGES[0].2;

const SAFETENSORS_PARAM_LEAF_DOM_50: &[u8] = b"QW35-24L-PARAM-RAW50-V2";
const SAFETENSORS_PARAM_NODE_DOM_50: &[u8] = b"QW35-24L-PARAM-NODE50-V2";
const BPE_ROM_RAW_DOM_50: &[u8] = b"QW35-24L-BPE-ROM50-V2";
const PUB_WEIGHT_TREE_NONCE: [u8; 32] = *b"QW35-24L-PUBWEIGHT-TREE-NONCE-V2";

pub const WST_EMBED: usize = 0; // m = 28: [d: 1024, v: 262144]
pub const WST_GDN_QKV: usize = 1; // m = 28: [d: 1024, c: 8192, g: 32]
pub const WST_MLP_GATE: usize = 2; // m = 27: [d: 1024, j: 4096, l: 32]
pub const WST_MLP_UP: usize = 3; // m = 27: [d: 1024, j: 4096, l: 32]
pub const WST_MLP_DOWN: usize = 4; // m = 27: [j: 4096, d: 1024, l: 32]
pub const WST_GDN_Z: usize = 5; // m = 26: [d: 1024, k: 2048, g: 32]
pub const WST_GDN_OUT: usize = 6; // m = 26: [k: 2048, d: 1024, g: 32]
pub const WST_GQA_Q: usize = 7; // m = 24: [d: 1024, dh: 256, hq: 8, q: 8]
pub const WST_GQA_GATE: usize = 8; // m = 24: [d: 1024, dh: 256, hq: 8, q: 8]
pub const WST_GQA_O: usize = 9; // m = 24: [k: 2048, d: 1024, q: 8]
pub const WST_GQA_K: usize = 10; // m = 22: [d: 1024, dh: 256, hkv: 2, q: 8]
pub const WST_GQA_V: usize = 11; // m = 22: [d: 1024, dh: 256, hkv: 2, q: 8]
pub const WST_GDN_CONV: usize = 12; // m = 20: [kw: 4, c: 8192, g: 32]
pub const WST_GDN_B: usize = 13; // m = 19: [d: 1024, h: 16, g: 32]
pub const WST_GDN_A: usize = 14; // m = 19: [d: 1024, h: 16, g: 32]
pub const WST_NORM1024: usize = 15; // m = 16: [d: 1024, slot: 64]
pub const WST_NORM_GQA256: usize = 16; // m = 15: [d: 256, hslot: 16, q: 8]
pub const WST_NORM_GDN128: usize = 17; // m = 13: [d: 128, gk: 64]
pub const WST_GDN_DT: usize = 18; // m = 9:  [h: 16, g: 32]
pub const WST_GDN_ALOG: usize = 19; // m = 9:  [h: 16, g: 32]

pub const WEIGHT_SUBTABLE_MVARS: [usize; 20] = [
    28, 28, 27, 27, 27, 26, 26, 24, 24, 24, 22, 22, 20, 19, 19, 16, 15, 13, 9, 9,
];

#[inline(always)]
pub fn div_round_i64(num: i64, den: i64) -> i64 {
    debug_assert!(den > 0);
    (num + (den / 2)).div_euclid(den)
}

#[inline(always)]
pub fn div_round_with_rem(num: i64, den: i64) -> (i64, u32) {
    debug_assert!(den > 0);
    let shifted = num + (den / 2);
    let q = shifted.div_euclid(den);
    let rem = shifted.rem_euclid(den) as u32;
    debug_assert!(num == den * q + (rem as i64) - (den / 2));
    (q, rem)
}

#[inline(always)]
fn bb_to_signed_i64(v: u32) -> i64 {
    let half = P_U32 / 2;
    if v <= half {
        v as i64
    } else {
        (v as i64) - (P as i64)
    }
}

// ================================================================================================
// §2. Deterministic Public Non-Linear LUTs (`SiLU`, `Sigmoid`, `Softplus`, `ExpNeg`, `Rsqrt`, `RoPE`)
// ================================================================================================

pub struct Full24LPublicLuts {
    pub silu_i64: Vec<i64>,
    pub silu_x_bb: Vec<u32>,
    pub silu_y_bb: Vec<u32>,
    pub sig_i64: Vec<i64>,
    pub sig_x_bb: Vec<u32>,
    pub sig_y_bb: Vec<u32>,
    pub sp_i64: Vec<i64>,
    pub sp_x_bb: Vec<u32>,
    pub sp_y_bb: Vec<u32>,
    pub expneg_i64: Vec<i64>,
    pub expneg_u_bb: Vec<u32>,
    pub expneg_y_bb: Vec<u32>,
    pub rsqrt_lut: Vec<u32>,
    pub rsqrt_norm_cols: [Vec<u32>; 5],
    pub rsqrt_slot_map: HashMap<(u8, u16), usize>,
    pub rope_diag_bb: Vec<u32>,
    pub rope_cross_bb: Vec<u32>,
    pub rope_cos_q10: [[i64; 32]; FULL_24L_SEQ_LEN],
    pub rope_sin_q10: [[i64; 32]; FULL_24L_SEQ_LEN],
}

pub fn public_luts_24l() -> &'static Full24LPublicLuts {
    static LUTS: OnceLock<Full24LPublicLuts> = OnceLock::new();
    LUTS.get_or_init(|| {
        let n_signed = 32_768usize;
        let mut silu_i64 = Vec::with_capacity(n_signed);
        let mut silu_x_bb = Vec::with_capacity(n_signed);
        let mut silu_y_bb = Vec::with_capacity(n_signed);
        let mut sig_i64 = Vec::with_capacity(n_signed);
        let mut sig_x_bb = Vec::with_capacity(n_signed);
        let mut sig_y_bb = Vec::with_capacity(n_signed);
        let mut sp_i64 = Vec::with_capacity(n_signed);
        let mut sp_x_bb = Vec::with_capacity(n_signed);
        let mut sp_y_bb = Vec::with_capacity(n_signed);

        for i in 0..n_signed {
            let x_q8 = (i as i64) - 16_384;
            let xf = (x_q8 as f64) / 256.0;
            let x_clamped = xf.clamp(-40.0, 40.0);
            let sig_f = 1.0 / (1.0 + (-x_clamped).exp());
            let silu_v = (256.0 * (xf * sig_f)).round() as i64;
            let sig_v = (1024.0 * sig_f).round() as i64;
            let sp_v = if xf > 30.0 {
                x_q8
            } else {
                (256.0 * (1.0 + x_clamped.exp()).ln()).round() as i64
            };
            let xb = bb_from_i64(x_q8);
            silu_i64.push(silu_v);
            silu_x_bb.push(xb);
            silu_y_bb.push(bb_from_i64(silu_v));
            sig_i64.push(sig_v);
            sig_x_bb.push(xb);
            sig_y_bb.push(sig_v as u32);
            sp_i64.push(sp_v);
            sp_x_bb.push(xb);
            sp_y_bb.push(sp_v as u32);
        }

        let mut expneg_i64 = Vec::with_capacity(n_signed);
        let mut expneg_u_bb = Vec::with_capacity(n_signed);
        let mut expneg_y_bb = Vec::with_capacity(n_signed);
        for u in 0..n_signed {
            let uf = (u as f64) / 256.0;
            let ev = (4096.0 * (-uf).exp()).round() as i64;
            expneg_i64.push(ev);
            expneg_u_bb.push(u as u32);
            expneg_y_bb.push(ev as u32);
        }

        let mut rsqrt_lut = vec![0u32; 16_384];
        for (u, dst) in rsqrt_lut.iter_mut().enumerate().skip(1) {
            let v = (262_144.0 / (u as f64).sqrt()).round() as u32;
            *dst = v.min(262_143);
        }

        let cap_rsqrt = 1usize << 17;
        let mut rsqrt_norm_cols: [Vec<u32>; 5] =
            std::array::from_fn(|_| Vec::with_capacity(cap_rsqrt));
        let mut rsqrt_slot_map = HashMap::with_capacity(103_000);
        rsqrt_norm_cols[0].push(0);
        rsqrt_norm_cols[1].push(1);
        rsqrt_norm_cols[2].push(0);
        rsqrt_norm_cols[3].push(0);
        rsqrt_norm_cols[4].push(0);
        rsqrt_slot_map.insert((255u8, 0u16), 0usize);

        for e in 0..=7u8 {
            let pow4 = 1u32 << (2 * e);
            let pow2 = 1u32 << e;
            let half_pow2 = if e == 0 { 0 } else { 1u32 << (e - 1) };
            let min_u = if e == 0 { 1usize } else { 4096usize };
            for (u, &lut_val) in rsqrt_lut.iter().enumerate().skip(min_u) {
                let slot = rsqrt_norm_cols[0].len();
                rsqrt_norm_cols[0].push(pow4);
                rsqrt_norm_cols[1].push(pow2);
                rsqrt_norm_cols[2].push(half_pow2);
                rsqrt_norm_cols[3].push(u as u32);
                rsqrt_norm_cols[4].push(lut_val);
                rsqrt_slot_map.insert((e, u as u16), slot);
            }
        }
        while rsqrt_norm_cols[0].len() < cap_rsqrt {
            rsqrt_norm_cols[0].push(0);
            rsqrt_norm_cols[1].push(1);
            rsqrt_norm_cols[2].push(0);
            rsqrt_norm_cols[3].push(0);
            rsqrt_norm_cols[4].push(0);
        }

        let mut rope_cos_q10 = [[0i64; 32]; FULL_24L_SEQ_LEN];
        let mut rope_sin_q10 = [[0i64; 32]; FULL_24L_SEQ_LEN];
        let mut rope_diag_bb = vec![0u32; GQA_DH * FULL_24L_SEQ_LEN];
        let mut rope_cross_bb = vec![0u32; GQA_DH * FULL_24L_SEQ_LEN];
        for t in 0..FULL_24L_SEQ_LEN {
            for pair in 0..32 {
                let freq = 1.0 / 10_000_000.0_f64.powf((2 * pair) as f64 / 64.0);
                let cs = (1024.0 * ((t as f64) * freq).cos()).round() as i64;
                let sn = (1024.0 * ((t as f64) * freq).sin()).round() as i64;
                rope_cos_q10[t][pair] = cs;
                rope_sin_q10[t][pair] = sn;
                rope_diag_bb[pair + (t << LOG_GQA_DH)] = bb_from_i64(cs);
                rope_diag_bb[(32 + pair) + (t << LOG_GQA_DH)] = bb_from_i64(cs);
                rope_cross_bb[pair + (t << LOG_GQA_DH)] = bb_from_i64(-sn);
                rope_cross_bb[(32 + pair) + (t << LOG_GQA_DH)] = bb_from_i64(sn);
            }
            for d in GQA_ROT_DIM..GQA_DH {
                rope_diag_bb[d + (t << LOG_GQA_DH)] = 1024;
                rope_cross_bb[d + (t << LOG_GQA_DH)] = 0;
            }
        }

        Full24LPublicLuts {
            silu_i64,
            silu_x_bb,
            silu_y_bb,
            sig_i64,
            sig_x_bb,
            sig_y_bb,
            sp_i64,
            sp_x_bb,
            sp_y_bb,
            expneg_i64,
            expneg_u_bb,
            expneg_y_bb,
            rsqrt_lut,
            rsqrt_norm_cols,
            rsqrt_slot_map,
            rope_diag_bb,
            rope_cross_bb,
            rope_cos_q10,
            rope_sin_q10,
        }
    })
}

pub fn eval_lt_const_mle(z: &[Ext10], bound: usize) -> Ext10 {
    let m = z.len();
    if bound == 0 {
        return Ext10::ZERO;
    }
    if bound >= (1usize << m) {
        return Ext10::ONE;
    }
    let mut suffix_eq = vec![Ext10::ONE; m + 1];
    for bit in (0..m).rev() {
        let b_val = if ((bound >> bit) & 1) == 1 {
            z[bit]
        } else {
            Ext10::ONE.sub(z[bit])
        };
        suffix_eq[bit] = suffix_eq[bit + 1].mul(b_val);
    }
    let mut acc = Ext10::ZERO;
    for bit in 0..m {
        if ((bound >> bit) & 1) == 1 {
            acc = acc.add(Ext10::ONE.sub(z[bit]).mul(suffix_eq[bit + 1]));
        }
    }
    acc
}

fn eval_cmp_ij_mle(z_i: &[Ext10], z_j: &[Ext10], strict_gt: bool) -> Ext10 {
    let eq_i = build_eq_table_lsb_ext10(z_i);
    let eq_j = build_eq_table_lsb_ext10(z_j);
    let mut acc = Ext10::ZERO;
    for (i, &eq_iv) in eq_i.iter().enumerate() {
        let hi = if strict_gt { i } else { i + 1 };
        let mut s = Ext10::ZERO;
        for &ej in &eq_j[..hi] {
            s = s.add(ej);
        }
        acc = acc.add(eq_iv.mul(s));
    }
    acc
}

// ================================================================================================
// §3. Public 24-Layer Checkpoint `Digest400` WHIR (`WeightModelRoot24L`, `mc = 22, mr = 9, blow = 4`)
// ================================================================================================

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct PublicWeightWhirShape24L {
    pub mr: usize,
    pub mc: usize,
    pub rd: usize,
    pub usable_rows: usize,
    pub w0: usize,
    pub blow: usize,
    pub n0: usize,
    pub subtables: Vec<SubtableMeta>,
}

impl PublicWeightWhirShape24L {
    pub fn canonical_24l() -> Self {
        let mut offset = 0usize;
        let mut subtables = Vec::with_capacity(WEIGHT_SUBTABLE_MVARS.len());
        for (id, &m_vars) in WEIGHT_SUBTABLE_MVARS.iter().enumerate() {
            assert_eq!(offset & ((1usize << m_vars) - 1), 0);
            subtables.push(SubtableMeta {
                id,
                m_vars,
                base_cell: offset,
            });
            offset += 1usize << m_vars;
        }
        let mc = 22usize;
        let w0 = 1usize << mc; // 4,194,304
        let usable_rows = offset.div_ceil(w0); // 271
        let rd = usable_rows.next_power_of_two(); // 512
        let mr = rd.trailing_zeros() as usize; // 9
        let blow = PUBLIC_WEIGHT_WHIR_STAGES[0].0; // 4
        let n0 = blow * w0; // 16,777,216 = 2^24
        Self {
            mr,
            mc,
            rd,
            usable_rows,
            w0,
            blow,
            n0,
            subtables,
        }
    }

    fn tag_bytes(&self) -> Vec<u8> {
        let mut b = Vec::with_capacity(12 + self.subtables.len() * 5);
        b.push(self.mr as u8);
        b.push(self.mc as u8);
        b.push(self.blow as u8);
        b.extend_from_slice(&(self.usable_rows as u16).to_le_bytes());
        b.extend_from_slice(&(self.subtables.len() as u16).to_le_bytes());
        for st in &self.subtables {
            b.push(st.m_vars as u8);
            b.extend_from_slice(&(st.base_cell as u32).to_le_bytes());
        }
        b
    }
}

/// Public 24-layer checkpoint commitment (`WeightModelRoot24L`) with 50-byte (`400`-bit) `cSHAKE256`
/// roots binding all `320` `model.language_model.*` tensors + `QwenBpeRom` + `< P/2` wrap-freedom guards.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct WeightModelRoot24L {
    pub weight_whir_root: Digest400,
    pub safetensors_param_root: Digest400,
    pub bpe_rom_root: Digest400,
    pub max_row_l1: u32,
    pub max_conv_l1: u32,
    pub max_gain_abs: u32,
    pub max_gdn_qk_gain: u32,
    pub max_scalar_abs: u32,
}

impl WeightModelRoot24L {
    pub fn write_to(&self, out: &mut Vec<u8>) {
        out.extend_from_slice(&self.weight_whir_root);
        out.extend_from_slice(&self.safetensors_param_root);
        out.extend_from_slice(&self.bpe_rom_root);
        out.extend_from_slice(&self.max_row_l1.to_le_bytes());
        out.extend_from_slice(&self.max_conv_l1.to_le_bytes());
        out.extend_from_slice(&self.max_gain_abs.to_le_bytes());
        out.extend_from_slice(&self.max_gdn_qk_gain.to_le_bytes());
        out.extend_from_slice(&self.max_scalar_abs.to_le_bytes());
    }

    pub fn read_from(cur: &mut ByteCursor<'_>) -> Result<Self, String> {
        Ok(Self {
            weight_whir_root: read_digest50(cur)?,
            safetensors_param_root: read_digest50(cur)?,
            bpe_rom_root: read_digest50(cur)?,
            max_row_l1: cur.read_u32()?,
            max_conv_l1: cur.read_u32()?,
            max_gain_abs: cur.read_u32()?,
            max_gdn_qk_gain: cur.read_u32()?,
            max_scalar_abs: cur.read_u32()?,
        })
    }

    pub fn absorb_into(&self, tr: &mut Ext10Transcript) {
        tr.absorb_digest50(b"w24l_whir_root", &self.weight_whir_root);
        tr.absorb_digest50(b"w24l_param_root", &self.safetensors_param_root);
        tr.absorb_digest50(b"w24l_bpe_root", &self.bpe_rom_root);
        tr.absorb_u32(b"w24l_max_l1", self.max_row_l1);
        tr.absorb_u32(b"w24l_conv_l1", self.max_conv_l1);
        tr.absorb_u32(b"w24l_gain_abs", self.max_gain_abs);
        tr.absorb_u32(b"w24l_qk_gain", self.max_gdn_qk_gain);
        tr.absorb_u32(b"w24l_scalar_abs", self.max_scalar_abs);
    }
}

pub struct PrecomputedModelWeights24L {
    pub model_root: WeightModelRoot24L,
    pub shape: PublicWeightWhirShape24L,
    pub rows_i16: Vec<Option<Vec<i16>>>,
    pub row_evals: Vec<Option<Vec<u32>>>,
    pub tree0: Vec<Vec<Digest400>>,
}

#[inline]
fn hash_pub_w_col_cshake50(col_idx: usize, col: &[u32]) -> Digest400 {
    let mut buf = Vec::with_capacity(32 + 4 + col.len() * 4);
    buf.extend_from_slice(&PUB_WEIGHT_TREE_NONCE);
    buf.extend_from_slice(&(col_idx as u32).to_le_bytes());
    for &v in col {
        buf.extend_from_slice(&v.to_le_bytes());
    }
    cshake256_50(PUB_W_S0_LEAF_DOM_50, &buf)
}

impl PrecomputedModelWeights24L {
    pub fn build_default() -> Result<Self, String> {
        Self::build_from_safetensors(QWEN35_SAFETENSORS_FILE, QWEN35_TOKENIZER_FILE)
    }

    pub fn build_from_safetensors(
        safetensors_path: impl AsRef<Path>,
        tokenizer_path: impl AsRef<Path>,
    ) -> Result<Self, String> {
        let mmap = MmapSafetensors::open(safetensors_path)?;
        let _bpe_rom = QwenBpeRom::load_from_path(tokenizer_path.as_ref())?;
        let raw_tok_bytes = std::fs::read(tokenizer_path.as_ref())
            .map_err(|e| format!("failed reading tokenizer.json: {e}"))?;
        let bpe_rom_root = cshake256_50(BPE_ROM_RAW_DOM_50, &raw_tok_bytes);

        let names: Vec<String> = mmap
            .tensors
            .keys()
            .filter(|k| k.starts_with("model.language_model."))
            .cloned()
            .collect();
        if names.len() != 320 {
            return Err(format!(
                "expected 320 model.language_model.* tensors, got {}",
                names.len()
            ));
        }
        let mut raw_leaves: Vec<Digest400> = names
            .par_iter()
            .map(|name| {
                let (info, raw) = mmap.tensor_bytes(name).expect("valid tensor slice");
                let mut hdr = Vec::with_capacity(80 + name.len());
                hdr.extend_from_slice(&(name.len() as u32).to_le_bytes());
                hdr.extend_from_slice(name.as_bytes());
                hdr.extend_from_slice(&(info.dtype.len() as u32).to_le_bytes());
                hdr.extend_from_slice(info.dtype.as_bytes());
                hdr.extend_from_slice(&(info.shape.len() as u32).to_le_bytes());
                for &d in &info.shape {
                    hdr.extend_from_slice(&(d as u64).to_le_bytes());
                }
                let raw_digest = cshake256_50(SAFETENSORS_PARAM_LEAF_DOM_50, raw);
                hdr.extend_from_slice(&raw_digest);
                cshake256_50(SAFETENSORS_PARAM_LEAF_DOM_50, &hdr)
            })
            .collect();
        let pad_leaves = raw_leaves.len().next_power_of_two();
        raw_leaves.resize(pad_leaves, [0u8; 50]);
        let param_tree = build_merkle_tree50(
            SAFETENSORS_PARAM_NODE_DOM_50,
            &PUB_WEIGHT_TREE_NONCE,
            raw_leaves,
        );
        let safetensors_param_root = param_tree.last().unwrap()[0];

        let shape = PublicWeightWhirShape24L::canonical_24l();
        let w0 = shape.w0;
        let mc = shape.mc;
        let mut rows_i16: Vec<Option<Vec<i16>>> = (0..shape.usable_rows).map(|_| None).collect();
        let mut max_row_l1 = 0u32;
        let mut max_conv_l1 = 0u32;
        let mut max_gain_abs = 0u32;
        let mut max_scalar_abs = 0u32;

        let quantize_checked_i16 = |f: f32, scale: f32, ctx: &str| -> Result<i16, String> {
            if !f.is_finite() {
                return Err(format!("non-finite weight {f} in {ctx}"));
            }
            let q = (f * scale).round();
            if !((-32_767.0..=32_767.0).contains(&q)) {
                return Err(format!(
                    "quantized weight {q} out of [-32767, 32767] in {ctx}"
                ));
            }
            Ok(q as i16)
        };

        let set_cell = |rows: &mut [Option<Vec<i16>>], st_id: usize, u: usize, val: i16| {
            assert_ne!(val, i16::MIN, "i16::MIN disallowed in weight cell");
            if val == 0 {
                return;
            }
            let cell = shape.subtables[st_id].base_cell + u;
            let r = cell >> mc;
            let col = cell & (w0 - 1);
            let row = rows[r].get_or_insert_with(|| vec![0i16; w0]);
            row[col] = val;
        };

        let load_2d_into = |rows: &mut [Option<Vec<i16>>],
                            max_l1_ref: &mut u32,
                            st_id: usize,
                            name: &str,
                            out_limit: usize,
                            in_dim: usize,
                            layer_offset_cells: usize|
         -> Result<(), String> {
            let (sh, vals) = mmap.read_f32(name)?;
            if sh.len() != 2 || sh[0] != out_limit || sh[1] != in_dim {
                return Err(format!("unexpected shape {sh:?} on {name}"));
            }
            let row_res: Result<(Vec<i16>, u64), String> = vals
                .par_chunks_exact(in_dim)
                .map(|row| -> Result<(Vec<i16>, u64), String> {
                    let mut out_r = Vec::with_capacity(in_dim);
                    let mut l1 = 0u64;
                    for &f in row {
                        let q = quantize_checked_i16(f, S_W as f32, name)?;
                        l1 += (q as i32).unsigned_abs() as u64;
                        out_r.push(q);
                    }
                    Ok((out_r, l1))
                })
                .try_reduce(
                    || (Vec::new(), 0u64),
                    |(mut v1, m1), (v2, m2)| {
                        v1.extend_from_slice(&v2);
                        Ok((v1, m1.max(m2)))
                    },
                );
            let (q_vals, mat_l1_u64) = row_res?;
            let mat_l1 =
                u32::try_from(mat_l1_u64).map_err(|_| format!("row L1 overflow on {name}"))?;
            if mat_l1 > *max_l1_ref {
                *max_l1_ref = mat_l1;
            }
            let base = shape.subtables[st_id].base_cell + layer_offset_cells;
            for j in 0..out_limit {
                let src = &q_vals[j * in_dim..(j + 1) * in_dim];
                let cell0 = base + j * in_dim;
                let r = cell0 >> mc;
                let col0 = cell0 & (w0 - 1);
                debug_assert!(col0 + in_dim <= w0);
                if src.iter().any(|&x| x != 0) {
                    let dst_row = rows[r].get_or_insert_with(|| vec![0i16; w0]);
                    dst_row[col0..col0 + in_dim].copy_from_slice(src);
                }
            }
            Ok(())
        };

        load_2d_into(
            &mut rows_i16,
            &mut max_row_l1,
            WST_EMBED,
            "model.language_model.embed_tokens.weight",
            VOCAB_SIZE,
            D_MODEL,
            0,
        )?;

        {
            let (_, fn_w) = mmap.read_f32("model.language_model.norm.weight")?;
            for (d, &w) in fn_w.iter().enumerate() {
                let q = quantize_checked_i16(1.0 + w, S_W as f32, "norm.weight")?;
                max_gain_abs = max_gain_abs.max((q as i32).unsigned_abs());
                set_cell(&mut rows_i16, WST_NORM1024, d + (24 << LOG_D_MODEL), q);
            }
        }

        let gdn_qk_l2_gain = ((2.0 * (S_W as f64)) / (GDN_D as f64).sqrt()).round() as i16;
        let max_gdn_qk_gain = (gdn_qk_l2_gain as i32).unsigned_abs();
        max_gain_abs = max_gain_abs.max(max_gdn_qk_gain);

        let mut gdn_ord = 0usize;
        let mut gqa_ord = 0usize;
        for l in 0..NUM_LAYERS {
            let pfx = format!("model.language_model.layers.{l}");
            let (_, ln1_w) = mmap.read_f32(&format!("{pfx}.input_layernorm.weight"))?;
            let (_, ln2_w) = mmap.read_f32(&format!("{pfx}.post_attention_layernorm.weight"))?;
            for d in 0..D_MODEL {
                let q1 = quantize_checked_i16(1.0 + ln1_w[d], S_W as f32, "input_layernorm")?;
                let q2 =
                    quantize_checked_i16(1.0 + ln2_w[d], S_W as f32, "post_attention_layernorm")?;
                max_gain_abs = max_gain_abs
                    .max((q1 as i32).unsigned_abs())
                    .max((q2 as i32).unsigned_abs());
                set_cell(&mut rows_i16, WST_NORM1024, d + (l << LOG_D_MODEL), q1);
                set_cell(
                    &mut rows_i16,
                    WST_NORM1024,
                    d + ((32 + l) << LOG_D_MODEL),
                    q2,
                );
            }

            load_2d_into(
                &mut rows_i16,
                &mut max_row_l1,
                WST_MLP_GATE,
                &format!("{pfx}.mlp.gate_proj.weight"),
                D_FF,
                D_MODEL,
                l << (LOG_D_MODEL + LOG_D_FF_PAD),
            )?;
            load_2d_into(
                &mut rows_i16,
                &mut max_row_l1,
                WST_MLP_UP,
                &format!("{pfx}.mlp.up_proj.weight"),
                D_FF,
                D_MODEL,
                l << (LOG_D_MODEL + LOG_D_FF_PAD),
            )?;
            {
                let (sh, dw) = mmap.read_f32(&format!("{pfx}.mlp.down_proj.weight"))?;
                if sh != vec![D_MODEL, D_FF] {
                    return Err(format!("bad down_proj shape {sh:?} at layer {l}"));
                }
                let base =
                    shape.subtables[WST_MLP_DOWN].base_cell + (l << (LOG_D_FF_PAD + LOG_D_MODEL));
                for d_out in 0..D_MODEL {
                    let row = &dw[d_out * D_FF..(d_out + 1) * D_FF];
                    let mut l1 = 0u64;
                    let cell0 = base + (d_out << LOG_D_FF_PAD);
                    let r = cell0 >> mc;
                    let col0 = cell0 & (w0 - 1);
                    let dst = rows_i16[r].get_or_insert_with(|| vec![0i16; w0]);
                    for (j, &f) in row.iter().enumerate() {
                        let q = quantize_checked_i16(f, S_W as f32, "down_proj")?;
                        l1 += (q as i32).unsigned_abs() as u64;
                        dst[col0 + j] = q;
                    }
                    let l1_u32 =
                        u32::try_from(l1).map_err(|_| "down_proj L1 overflow".to_string())?;
                    if l1_u32 > max_row_l1 {
                        max_row_l1 = l1_u32;
                    }
                }
            }

            if l % 4 != 3 {
                let g = gdn_ord;
                gdn_ord += 1;
                load_2d_into(
                    &mut rows_i16,
                    &mut max_row_l1,
                    WST_GDN_QKV,
                    &format!("{pfx}.linear_attn.in_proj_qkv.weight"),
                    GDN_QKV_DIM,
                    D_MODEL,
                    g << (LOG_D_MODEL + LOG_GDN_QKV_PAD),
                )?;
                load_2d_into(
                    &mut rows_i16,
                    &mut max_row_l1,
                    WST_GDN_Z,
                    &format!("{pfx}.linear_attn.in_proj_z.weight"),
                    2048,
                    D_MODEL,
                    g << (LOG_D_MODEL + 11),
                )?;
                load_2d_into(
                    &mut rows_i16,
                    &mut max_row_l1,
                    WST_GDN_OUT,
                    &format!("{pfx}.linear_attn.out_proj.weight"),
                    D_MODEL,
                    2048,
                    g << (11 + LOG_D_MODEL),
                )?;
                load_2d_into(
                    &mut rows_i16,
                    &mut max_row_l1,
                    WST_GDN_B,
                    &format!("{pfx}.linear_attn.in_proj_b.weight"),
                    GDN_H,
                    D_MODEL,
                    g << (LOG_D_MODEL + LOG_GDN_H),
                )?;
                load_2d_into(
                    &mut rows_i16,
                    &mut max_row_l1,
                    WST_GDN_A,
                    &format!("{pfx}.linear_attn.in_proj_a.weight"),
                    GDN_H,
                    D_MODEL,
                    g << (LOG_D_MODEL + LOG_GDN_H),
                )?;

                let (csh, cwf) = mmap.read_f32(&format!("{pfx}.linear_attn.conv1d.weight"))?;
                if csh != vec![GDN_QKV_DIM, 1, 4] {
                    return Err(format!("bad conv1d shape {csh:?}"));
                }
                for c in 0..GDN_QKV_DIM {
                    let mut cl1 = 0u64;
                    for kw in 0..4 {
                        let q = quantize_checked_i16(cwf[c * 4 + kw], S_W as f32, "conv1d")?;
                        cl1 += (q as i32).unsigned_abs() as u64;
                        set_cell(
                            &mut rows_i16,
                            WST_GDN_CONV,
                            kw + (c << 2) + (g << (2 + LOG_GDN_QKV_PAD)),
                            q,
                        );
                    }
                    let cl1_u32 =
                        u32::try_from(cl1).map_err(|_| "conv1d L1 overflow".to_string())?;
                    if cl1_u32 > max_conv_l1 {
                        max_conv_l1 = cl1_u32;
                    }
                }

                let (_, dt_f) = mmap.read_f32(&format!("{pfx}.linear_attn.dt_bias"))?;
                let (_, alog_f) = mmap.read_f32(&format!("{pfx}.linear_attn.A_log"))?;
                for h in 0..GDN_H {
                    let dt_q8 = quantize_checked_i16(dt_f[h], S_ACT as f32, "dt_bias")?;
                    let ea_q9 = quantize_checked_i16(alog_f[h].exp(), S_W as f32, "A_log")?;
                    max_scalar_abs = max_scalar_abs
                        .max((dt_q8 as i32).unsigned_abs())
                        .max((ea_q9 as i32).unsigned_abs());
                    set_cell(&mut rows_i16, WST_GDN_DT, h + (g << LOG_GDN_H), dt_q8);
                    set_cell(&mut rows_i16, WST_GDN_ALOG, h + (g << LOG_GDN_H), ea_q9);
                }

                let (_, yn_w) = mmap.read_f32(&format!("{pfx}.linear_attn.norm.weight"))?;
                for (d, &yn_val) in yn_w.iter().enumerate().take(GDN_D) {
                    set_cell(
                        &mut rows_i16,
                        WST_NORM_GDN128,
                        d + ((3 * g) << LOG_GDN_D),
                        gdn_qk_l2_gain,
                    );
                    set_cell(
                        &mut rows_i16,
                        WST_NORM_GDN128,
                        d + ((3 * g + 1) << LOG_GDN_D),
                        gdn_qk_l2_gain,
                    );
                    let qy = quantize_checked_i16(yn_val, S_W as f32, "linear_attn.norm")?;
                    max_gain_abs = max_gain_abs.max((qy as i32).unsigned_abs());
                    set_cell(
                        &mut rows_i16,
                        WST_NORM_GDN128,
                        d + ((3 * g + 2) << LOG_GDN_D),
                        qy,
                    );
                }
            } else {
                let q = gqa_ord;
                gqa_ord += 1;
                let (qsh, qwf) = mmap.read_f32(&format!("{pfx}.self_attn.q_proj.weight"))?;
                if qsh != vec![4096, D_MODEL] {
                    return Err(format!("bad q_proj shape {qsh:?}"));
                }
                for hq in 0..GQA_HQ {
                    for dh in 0..GQA_DH {
                        let row_q = &qwf[(hq * 512 + dh) * D_MODEL..(hq * 512 + dh + 1) * D_MODEL];
                        let row_g = &qwf
                            [(hq * 512 + 256 + dh) * D_MODEL..(hq * 512 + 256 + dh + 1) * D_MODEL];
                        let idx_sub =
                            (dh << LOG_D_MODEL) + (hq << (LOG_D_MODEL + LOG_GQA_DH)) + (q << 21);
                        let cell_q = shape.subtables[WST_GQA_Q].base_cell + idx_sub;
                        let cell_g = shape.subtables[WST_GQA_GATE].base_cell + idx_sub;
                        let mut l1_q = 0u64;
                        let mut l1_g = 0u64;
                        {
                            let dst_q =
                                rows_i16[cell_q >> mc].get_or_insert_with(|| vec![0i16; w0]);
                            let col_q = cell_q & (w0 - 1);
                            for (d, &f) in row_q.iter().enumerate() {
                                let v = quantize_checked_i16(f, S_W as f32, "q_proj")?;
                                l1_q += (v as i32).unsigned_abs() as u64;
                                dst_q[col_q + d] = v;
                            }
                        }
                        {
                            let dst_g =
                                rows_i16[cell_g >> mc].get_or_insert_with(|| vec![0i16; w0]);
                            let col_g = cell_g & (w0 - 1);
                            for (d, &f) in row_g.iter().enumerate() {
                                let v = quantize_checked_i16(f, S_W as f32, "q_proj_gate")?;
                                l1_g += (v as i32).unsigned_abs() as u64;
                                dst_g[col_g + d] = v;
                            }
                        }
                        let l1_qg = u32::try_from(l1_q.max(l1_g))
                            .map_err(|_| "q_proj L1 overflow".to_string())?;
                        max_row_l1 = max_row_l1.max(l1_qg);
                    }
                }

                load_2d_into(
                    &mut rows_i16,
                    &mut max_row_l1,
                    WST_GQA_K,
                    &format!("{pfx}.self_attn.k_proj.weight"),
                    512,
                    D_MODEL,
                    q << (LOG_D_MODEL + 9),
                )?;
                load_2d_into(
                    &mut rows_i16,
                    &mut max_row_l1,
                    WST_GQA_V,
                    &format!("{pfx}.self_attn.v_proj.weight"),
                    512,
                    D_MODEL,
                    q << (LOG_D_MODEL + 9),
                )?;
                load_2d_into(
                    &mut rows_i16,
                    &mut max_row_l1,
                    WST_GQA_O,
                    &format!("{pfx}.self_attn.o_proj.weight"),
                    D_MODEL,
                    2048,
                    q << (11 + LOG_D_MODEL),
                )?;

                let (_, qn_w) = mmap.read_f32(&format!("{pfx}.self_attn.q_norm.weight"))?;
                let (_, kn_w) = mmap.read_f32(&format!("{pfx}.self_attn.k_norm.weight"))?;
                for d in 0..GQA_DH {
                    let qq = quantize_checked_i16(1.0 + qn_w[d], S_W as f32, "q_norm")?;
                    let qk = quantize_checked_i16(1.0 + kn_w[d], S_W as f32, "k_norm")?;
                    max_gain_abs = max_gain_abs
                        .max((qq as i32).unsigned_abs())
                        .max((qk as i32).unsigned_abs());
                    for hslot in 0..8 {
                        set_cell(
                            &mut rows_i16,
                            WST_NORM_GQA256,
                            d + (hslot << LOG_GQA_DH) + (q << (LOG_GQA_DH + 4)),
                            qq,
                        );
                    }
                    for hslot in 8..10 {
                        set_cell(
                            &mut rows_i16,
                            WST_NORM_GQA256,
                            d + (hslot << LOG_GQA_DH) + (q << (LOG_GQA_DH + 4)),
                            qk,
                        );
                    }
                }
            }
        }
        assert_eq!(gdn_ord, NUM_GDN_LAYERS);
        assert_eq!(gqa_ord, NUM_GQA_LAYERS);

        if max_row_l1 > MAX_ALLOWED_ROW_L1
            || max_conv_l1 > MAX_ALLOWED_CONV_L1
            || max_gain_abs > MAX_ALLOWED_GAIN_ABS
            || max_gdn_qk_gain > MAX_ALLOWED_GDN_QK_GAIN
            || max_scalar_abs > MAX_ALLOWED_SCALAR_ABS
        {
            return Err(format!(
                "weight L1 bounds exceeded: row={max_row_l1}, conv={max_conv_l1}, gain={max_gain_abs}, qk={max_gdn_qk_gain}, scalar={max_scalar_abs}"
            ));
        }

        // Parallel coset-NTT encoding (`N_0 = 2^{24}`) on non-zero rows ONLY (`199` rows = `12.4 GiB`):
        let log_n0 = shape.n0.trailing_zeros() as usize;
        let shift = canonical_coset_shift_bb_26(log_n0);
        let ntt_plan = PackedNttPlanBb::new(shape.n0);
        let mut shift_pows = Vec::with_capacity(w0);
        let mut cur = 1u32;
        for _ in 0..w0 {
            shift_pows.push(cur);
            cur = bmul(cur, shift);
        }

        let row_evals: Vec<Option<Vec<u32>>> = rows_i16
            .par_iter()
            .map(|opt_row| {
                let row = opt_row.as_ref()?;
                let mut buf = vec![0u32; shape.n0];
                for (k, &v) in row.iter().enumerate() {
                    let vi = v as i32;
                    if vi != 0 {
                        let vb = if vi > 0 {
                            vi as u32
                        } else {
                            P_U32 - ((-vi) as u32)
                        };
                        buf[k] = bmul(vb, shift_pows[k]);
                    }
                }
                ntt_plan.forward_in_place(&mut buf);
                Some(buf)
            })
            .collect();

        let tile = 64usize;
        let usable = shape.usable_rows;
        let leaves: Vec<Digest400> = (0..(shape.n0 / tile))
            .into_par_iter()
            .flat_map_iter(|blk| {
                let j0 = blk * tile;
                let mut tile_cols = vec![0u32; tile * usable];
                for (r, opt_ev) in row_evals.iter().enumerate() {
                    if let Some(ev) = opt_ev {
                        let slice = &ev[j0..j0 + tile];
                        for dj in 0..tile {
                            tile_cols[dj * usable + r] = slice[dj];
                        }
                    }
                }
                (0..tile).map(move |dj| {
                    let col = &tile_cols[dj * usable..(dj + 1) * usable];
                    hash_pub_w_col_cshake50(j0 + dj, col)
                })
            })
            .collect();
        let tree0 = build_merkle_tree50(PUB_W_S0_NODE_DOM_50, &PUB_WEIGHT_TREE_NONCE, leaves);
        let weight_whir_root = tree0.last().unwrap()[0];

        Ok(Self {
            model_root: WeightModelRoot24L {
                weight_whir_root,
                safetensors_param_root,
                bpe_rom_root,
                max_row_l1,
                max_conv_l1,
                max_gain_abs,
                max_gdn_qk_gain,
                max_scalar_abs,
            },
            shape,
            rows_i16,
            row_evals,
            tree0,
        })
    }

    #[inline]
    pub fn read_i64(&self, st_id: usize, u: usize) -> i64 {
        let cell = self.shape.subtables[st_id].base_cell + u;
        let r = cell >> self.shape.mc;
        let col = cell & (self.shape.w0 - 1);
        self.rows_i16[r].as_ref().map_or(0, |row| row[col] as i64)
    }

    #[inline]
    pub fn row_slice_i16<'a>(
        &'a self,
        st_id: usize,
        offset_in_st: usize,
        len: usize,
        zero_scratch: &'a [i16],
    ) -> &'a [i16] {
        let cell = self.shape.subtables[st_id].base_cell + offset_in_st;
        let r = cell >> self.shape.mc;
        let col = cell & (self.shape.w0 - 1);
        debug_assert!(col + len <= self.shape.w0);
        match &self.rows_i16[r] {
            Some(row) => &row[col..col + len],
            None => &zero_scratch[..len],
        }
    }

    pub fn fold_mid_weight_for_einsum(
        &self,
        st_id: usize,
        log_d: usize,
        log_mid: usize,
        log_hi: usize,
        z_mid: &[Ext10],
    ) -> Vec<Ext10> {
        let d_len = 1usize << log_d;
        let hi_len = 1usize << log_hi;
        assert_eq!(log_d + log_mid + log_hi, self.shape.subtables[st_id].m_vars);
        let eq_mid = build_eq_table_lsb_ext10(z_mid);
        let base_st = self.shape.subtables[st_id].base_cell;
        let mc = self.shape.mc;
        let w0 = self.shape.w0;
        let p_i128 = P as i128;

        let pairs: Vec<Vec<Ext10>> = (0..hi_len)
            .into_par_iter()
            .map(|hi| {
                let mut acc_d = vec![[0i128; 10]; d_len];
                let hi_base = base_st + (hi << (log_d + log_mid));
                for (m, eq_mv) in eq_mid.iter().enumerate() {
                    let ew = eq_mv.0;
                    let cell0 = hi_base + (m << log_d);
                    let r = cell0 >> mc;
                    if let Some(row) = &self.rows_i16[r] {
                        let col0 = cell0 & (w0 - 1);
                        let sl = &row[col0..col0 + d_len];
                        for d in 0..d_len {
                            let v = sl[d] as i128;
                            if v != 0 {
                                for l in 0..10 {
                                    acc_d[d][l] += v * (ew[l] as i128);
                                }
                            }
                        }
                    }
                }
                acc_d
                    .into_iter()
                    .map(|a| Ext10(std::array::from_fn(|l| a[l].rem_euclid(p_i128) as u32)))
                    .collect()
            })
            .collect();

        let mut out = vec![Ext10::ZERO; hi_len * d_len];
        for (hi, vec_d) in pairs.into_iter().enumerate() {
            for (d, val) in vec_d.into_iter().enumerate() {
                out[hi + (d << log_hi)] = val;
            }
        }
        out
    }

    pub fn eval_subtable_point(&self, st_id: usize, pt: &[Ext10]) -> Ext10 {
        let st = self.shape.subtables[st_id];
        assert_eq!(pt.len(), st.m_vars);
        let mc = self.shape.mc;
        let w0 = self.shape.w0;
        let p_i128 = P as i128;
        if st.m_vars <= mc {
            let eq = build_eq_table_lsb_ext10(pt);
            let r = st.base_cell >> mc;
            let col0 = st.base_cell & (w0 - 1);
            let Some(row) = &self.rows_i16[r] else {
                return Ext10::ZERO;
            };
            let sl = &row[col0..col0 + eq.len()];
            let mut acc = [0i128; 10];
            for (&v, &e) in sl.iter().zip(eq.iter()) {
                let vi = v as i128;
                if vi != 0 {
                    for (slot, &el) in acc.iter_mut().zip(e.0.iter()) {
                        *slot += vi * (el as i128);
                    }
                }
            }
            Ext10(std::array::from_fn(|l| acc[l].rem_euclid(p_i128) as u32))
        } else {
            let eq_col = build_eq_table_lsb_ext10(&pt[..mc]);
            let eq_row = build_eq_table_lsb_ext10(&pt[mc..]);
            let r_start = st.base_cell >> mc;
            (0..eq_row.len())
                .into_par_iter()
                .map(|dr| {
                    let rw = eq_row[dr];
                    let Some(row) = &self.rows_i16[r_start + dr] else {
                        return Ext10::ZERO;
                    };
                    let mut acc = [0i128; 10];
                    for (&v, &ec) in row.iter().zip(eq_col.iter()) {
                        let vi = v as i128;
                        if vi != 0 {
                            for (slot, &el) in acc.iter_mut().zip(ec.0.iter()) {
                                *slot += vi * (el as i128);
                            }
                        }
                    }
                    let dot = Ext10(std::array::from_fn(|l| acc[l].rem_euclid(p_i128) as u32));
                    rw.mul(dot)
                })
                .reduce(|| Ext10::ZERO, |a, b| a.add(b))
        }
    }
}

// ================================================================================================
// §4. Memory-Lean `PublicWeightOpeningProof24L` over `Ext10` + Progressive Shift-Batched WHIR
// ================================================================================================

#[derive(Clone, Debug)]
pub struct PublicWeightClaim24L {
    pub terms: Vec<(usize, Vec<Ext10>, Ext10)>,
    pub rhs: Ext10,
}

impl PublicWeightClaim24L {
    pub fn point_eval(subtable: usize, point: Vec<Ext10>, rhs: Ext10) -> Self {
        Self {
            terms: vec![(subtable, point, Ext10::ONE)],
            rhs,
        }
    }
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct PublicWeightOpeningProof24L {
    pub row_sc_rounds: Vec<[Ext10; 3]>,
    pub col_sc_rounds: Vec<[Ext10; 3]>,
    pub u_eval_at_zeta: Ext10,
    pub u_prox_at_zeta: Ext10,
    pub s0_col_vals: Vec<u32>,
    pub s0_multiproof: MerkleMultiProof50,
    pub cascade_levels: Vec<WhirCascadeLevelProofExt10>,
    pub final_poly: Vec<Ext10>,
}

impl PublicWeightOpeningProof24L {
    pub fn write_to(&self, out: &mut Vec<u8>) {
        out.push(self.row_sc_rounds.len() as u8);
        out.push(self.col_sc_rounds.len() as u8);
        let mut hdr =
            Vec::with_capacity(2 + (self.row_sc_rounds.len() + self.col_sc_rounds.len()) * 3);
        hdr.push(self.u_eval_at_zeta);
        hdr.push(self.u_prox_at_zeta);
        for r in &self.row_sc_rounds {
            hdr.extend_from_slice(r);
        }
        for r in &self.col_sc_rounds {
            hdr.extend_from_slice(r);
        }
        pack_ext10_slice(&hdr, out);
        pack_bb_31b(&self.s0_col_vals, out);
        self.s0_multiproof.write_to(out);
        out.push(self.cascade_levels.len() as u8);
        for cl in &self.cascade_levels {
            cl.write_to(out);
        }
        pack_ext10_slice(&self.final_poly, out);
    }

    pub fn read_from(cur: &mut ByteCursor<'_>) -> Result<Self, String> {
        let n_rsc = cur.read_u8()? as usize;
        let n_csc = cur.read_u8()? as usize;
        if n_rsc != 9 || n_csc != 22 {
            return Err("invalid PublicWeightOpeningProof24L round counts".into());
        }
        let need = 2 + (n_rsc + n_csc) * 3;
        let hdr = unpack_ext10_slice(cur, need)?;
        if hdr.len() != need {
            return Err("PublicWeightOpeningProof24L header mismatch".into());
        }
        let u_eval_at_zeta = hdr[0];
        let u_prox_at_zeta = hdr[1];
        let row_sc_rounds = (0..n_rsc)
            .map(|i| [hdr[2 + 3 * i], hdr[2 + 3 * i + 1], hdr[2 + 3 * i + 2]])
            .collect();
        let col_sc_rounds = (0..n_csc)
            .map(|i| {
                let st = 2 + 3 * (n_rsc + i);
                [hdr[st], hdr[st + 1], hdr[st + 2]]
            })
            .collect();
        let s0_col_vals = unpack_bb_31b(cur, 1 << 20)?;
        let s0_multiproof = MerkleMultiProof50::read_from(cur)?;
        let n_cl = cur.read_u8()? as usize;
        if n_cl == 0 || n_cl > 8 {
            return Err("invalid PublicWeightOpeningProof24L cascade count".into());
        }
        let mut cascade_levels = Vec::with_capacity(n_cl);
        for _ in 0..n_cl {
            cascade_levels.push(WhirCascadeLevelProofExt10::read_from(cur)?);
        }
        let final_poly = unpack_ext10_slice(cur, 256)?;
        Ok(Self {
            row_sc_rounds,
            col_sc_rounds,
            u_eval_at_zeta,
            u_prox_at_zeta,
            s0_col_vals,
            s0_multiproof,
            cascade_levels,
            final_poly,
        })
    }
}

fn combine_sparse_i16_rows_ext10(
    rows_i16: &[Option<Vec<i16>>],
    w0: usize,
    row_weights: &[Ext10],
) -> Vec<Ext10> {
    let mut out = vec![Ext10::ZERO; w0];
    let p_i128 = P as i128;
    let active: Vec<(usize, Ext10)> = row_weights
        .iter()
        .copied()
        .enumerate()
        .filter(|&(r, w)| r < rows_i16.len() && rows_i16[r].is_some() && !w.is_zero())
        .collect();
    out.par_chunks_mut(512).enumerate().for_each(|(blk, dst)| {
        let c0 = blk * 512;
        let mut acc = vec![[0i128; 10]; dst.len()];
        for (step, &(r, rw)) in active.iter().enumerate() {
            let row = rows_i16[r].as_ref().unwrap();
            let sl = &row[c0..c0 + dst.len()];
            let w = rw.0;
            for (dc, &v) in sl.iter().enumerate() {
                let vi = v as i128;
                if vi != 0 {
                    for l in 0..10 {
                        acc[dc][l] += vi * (w[l] as i128);
                    }
                }
            }
            if (step & 15) == 15 {
                for a in &mut acc {
                    for l in a.iter_mut() {
                        *l = l.rem_euclid(p_i128);
                    }
                }
            }
        }
        for (dc, slot) in dst.iter_mut().enumerate() {
            *slot = Ext10(std::array::from_fn(|l| {
                acc[dc][l].rem_euclid(p_i128) as u32
            }));
        }
    });
    out
}

pub fn open_public_weight_whir_24l(
    weights: &PrecomputedModelWeights24L,
    claims: &[PublicWeightClaim24L],
    tr: &mut Ext10Transcript,
) -> PublicWeightOpeningProof24L {
    let sh = &weights.shape;
    tr.absorb_digest50(b"pubw_root", &weights.model_root.weight_whir_root);
    tr.absorb_bytes(b"pubw_shape", &sh.tag_bytes());
    tr.absorb_u32(b"pubw_ncl", claims.len() as u32);
    for cl in claims {
        tr.absorb_u32(b"pubw_nterms", cl.terms.len() as u32);
        for (st_id, pt, w) in &cl.terms {
            tr.absorb_u32(b"pubw_stid", *st_id as u32);
            tr.absorb_ext10_slice(b"pubw_pt", pt);
            tr.absorb_ext10(b"pubw_wt", *w);
        }
        tr.absorb_ext10(b"pubw_rhs", cl.rhs);
    }
    let beta = tr.squeeze_ext10(b"pubw_beta", true);

    let mut flat_terms: Vec<(Ext10, usize, Vec<Ext10>)> = Vec::new();
    let mut b_pw = Ext10::ONE;
    for cl in claims {
        for (st_id, pt, w) in &cl.terms {
            flat_terms.push((b_pw.mul(*w), *st_id, pt.clone()));
        }
        b_pw = b_pw.mul(beta);
    }

    let p_i128 = P as i128;
    let p_i64 = P as i64;
    let term_pairs: Vec<(Vec<Ext10>, Vec<Ext10>)> = flat_terms
        .par_iter()
        .map(|&(scale, st_id, ref pt)| {
            let st = sh.subtables[st_id];
            assert_eq!(pt.len(), st.m_vars);
            let mut a_row = vec![Ext10::ZERO; sh.rd];
            let mut m_row = vec![Ext10::ZERO; sh.rd];
            if st.m_vars <= sh.mc {
                let r_owner = st.base_cell >> sh.mc;
                let col0 = st.base_cell & (sh.w0 - 1);
                a_row[r_owner] = scale;
                let eq_lo = build_eq_table_lsb_ext10(pt);
                for (r_idx, m_slot) in m_row.iter_mut().enumerate().take(sh.usable_rows) {
                    if let Some(row) = &weights.rows_i16[r_idx] {
                        let sl = &row[col0..col0 + eq_lo.len()];
                        let mut acc = [0i128; 10];
                        for (&v, &e) in sl.iter().zip(eq_lo.iter()) {
                            let vi = v as i128;
                            if vi != 0 {
                                for (slot, &el) in acc.iter_mut().zip(e.0.iter()) {
                                    *slot += vi * (el as i128);
                                }
                            }
                        }
                        *m_slot = Ext10(std::array::from_fn(|l| acc[l].rem_euclid(p_i128) as u32));
                    }
                }
            } else {
                let eq_lo10 = build_eq_table_lsb_ext10(&pt[..10]);
                let eq_hi = build_eq_table_lsb_ext10(&pt[10..sh.mc]);
                let eq_r = build_eq_table_lsb_ext10(&pt[sh.mc..]);
                let r_start = st.base_cell >> sh.mc;
                for (dr, &er) in eq_r.iter().enumerate() {
                    a_row[r_start + dr] = scale.mul(er);
                }
                let active_hi: Vec<(usize, Ext10)> = eq_hi
                    .iter()
                    .copied()
                    .enumerate()
                    .filter(|&(_, eh)| !eh.is_zero())
                    .collect();
                for (r_idx, m_slot) in m_row.iter_mut().enumerate().take(sh.usable_rows) {
                    if let Some(row) = &weights.rows_i16[r_idx] {
                        let mut row_dot = Ext10::ZERO;
                        for &(hi, eh) in &active_hi {
                            let sl = &row[(hi << 10)..((hi + 1) << 10)];
                            let mut b_acc = [0i64; 10];
                            for (lo, &v) in sl.iter().enumerate() {
                                if v != 0 {
                                    let vi = v as i64;
                                    let ew = eq_lo10[lo].0;
                                    for l in 0..10 {
                                        b_acc[l] += vi * (ew[l] as i64);
                                    }
                                }
                            }
                            let blk_ext =
                                Ext10(std::array::from_fn(|l| b_acc[l].rem_euclid(p_i64) as u32));
                            row_dot = row_dot.add(eh.mul(blk_ext));
                        }
                        *m_slot = row_dot;
                    }
                }
            }
            (a_row, m_row)
        })
        .collect();

    let mut cur_pairs = term_pairs;
    let mut row_sc_rounds = Vec::with_capacity(sh.mr);
    let mut r_row = Vec::with_capacity(sh.mr);
    let mut cur_r_len = sh.rd;
    for _ in 0..sh.mr {
        let half = cur_r_len / 2;
        let (mut c0, mut c1, mut c2) = (Ext10::ZERO, Ext10::ZERO, Ext10::ZERO);
        for (a_v, m_v) in &cur_pairs {
            for u in 0..half {
                let (a0, a1) = (a_v[2 * u], a_v[2 * u + 1]);
                let (m0, m1) = (m_v[2 * u], m_v[2 * u + 1]);
                if a0.is_zero() && a1.is_zero() {
                    continue;
                }
                let da = a1.sub(a0);
                let dm = m1.sub(m0);
                c0 = c0.add(a0.mul(m0));
                c1 = c1.add(a0.mul(dm).add(da.mul(m0)));
                c2 = c2.add(da.mul(dm));
            }
        }
        let poly = [c0, c1, c2];
        tr.absorb_ext10_slice(b"pubw_rsc", &poly);
        let ch = tr.squeeze_ext10(b"pubw_rz", true);
        row_sc_rounds.push(poly);
        r_row.push(ch);
        for (a_v, m_v) in &mut cur_pairs {
            *a_v = fold_ext10(a_v, ch);
            *m_v = fold_ext10(m_v, ch);
        }
        cur_r_len = half;
    }

    let eq_r_row = build_eq_table_lsb_ext10(&r_row);
    let u_eval = combine_sparse_i16_rows_ext10(&weights.rows_i16, sh.w0, &eq_r_row);

    let mut v_col = vec![Ext10::ZERO; sh.w0];
    for (&(_, st_id, ref pt), (a_folded, _)) in flat_terms.iter().zip(cur_pairs.iter()) {
        let row_scalar = a_folded[0];
        let st = sh.subtables[st_id];
        if st.m_vars <= sh.mc {
            let col0 = st.base_cell & (sh.w0 - 1);
            let eq_lo = build_eq_table_lsb_ext10(pt);
            for (dc, &e) in eq_lo.iter().enumerate() {
                v_col[col0 + dc] = v_col[col0 + dc].add(row_scalar.mul(e));
            }
        } else {
            let eq_lo10 = build_eq_table_lsb_ext10(&pt[..10]);
            let eq_hi = build_eq_table_lsb_ext10(&pt[10..sh.mc]);
            for (hi, &eh) in eq_hi.iter().enumerate() {
                if eh.is_zero() {
                    continue;
                }
                let sc_hi = row_scalar.mul(eh);
                let dst = &mut v_col[(hi << 10)..((hi + 1) << 10)];
                for (lo, &el) in eq_lo10.iter().enumerate() {
                    dst[lo] = dst[lo].add(sc_hi.mul(el));
                }
            }
        }
    }

    let mut v_cur = v_col;
    let mut u_cur = u_eval.clone();
    let mut col_sc_rounds = Vec::with_capacity(sh.mc);
    let mut zeta = Vec::with_capacity(sh.mc);
    for _ in 0..sh.mc {
        let half = v_cur.len() / 2;
        let eval_u = |u: usize| -> [Ext10; 3] {
            let (v0, v1) = (v_cur[2 * u], v_cur[2 * u + 1]);
            let (p0, p1) = (u_cur[2 * u], u_cur[2 * u + 1]);
            let dv = v1.sub(v0);
            let dp = p1.sub(p0);
            [v0.mul(p0), v0.mul(dp).add(dv.mul(p0)), dv.mul(dp)]
        };
        let poly = if half >= 2048 {
            (0..half).into_par_iter().map(eval_u).reduce(
                || [Ext10::ZERO; 3],
                |a, b| [a[0].add(b[0]), a[1].add(b[1]), a[2].add(b[2])],
            )
        } else {
            let mut acc = [Ext10::ZERO; 3];
            for u in 0..half {
                let x = eval_u(u);
                for k in 0..3 {
                    acc[k] = acc[k].add(x[k]);
                }
            }
            acc
        };
        tr.absorb_ext10_slice(b"pubw_csc", &poly);
        let zi = tr.squeeze_ext10(b"pubw_cz", true);
        col_sc_rounds.push(poly);
        zeta.push(zi);
        if half >= 4096 {
            v_cur = (0..half)
                .into_par_iter()
                .map(|u| v_cur[2 * u].add(zi.mul(v_cur[2 * u + 1].sub(v_cur[2 * u]))))
                .collect();
            u_cur = (0..half)
                .into_par_iter()
                .map(|u| u_cur[2 * u].add(zi.mul(u_cur[2 * u + 1].sub(u_cur[2 * u]))))
                .collect();
        } else {
            v_cur = fold_ext10(&v_cur, zi);
            u_cur = fold_ext10(&u_cur, zi);
        }
    }
    let u_eval_at_zeta = u_cur[0];
    tr.absorb_ext10(b"pubw_uez", u_eval_at_zeta);

    // Uniform linear `d = 1` proximity weights (`[DKT26]` Thm 5.10/5.12):
    let gammas = tr.squeeze_ext10_vec(b"pubw_gammas", sh.usable_rows, true);
    let u_prox = combine_sparse_i16_rows_ext10(&weights.rows_i16, sh.w0, &gammas);
    let eq_zeta = build_eq_table_lsb_ext10(&zeta);
    let u_prox_at_zeta = u_prox
        .par_iter()
        .zip(eq_zeta.par_iter())
        .map(|(&u, &e)| u.mul(e))
        .reduce(|| Ext10::ZERO, |a, b| a.add(b));
    tr.absorb_ext10(b"pubw_uprz", u_prox_at_zeta);
    let th_ev = tr.squeeze_ext10(b"pubw_thev", true);

    let cur_poly: Vec<Ext10> = u_prox
        .par_iter()
        .zip(u_eval.par_iter())
        .map(|(&p, &e)| p.add(th_ev.mul(e)))
        .collect();

    let mut s0_col_vals = Vec::new();
    let mut s0_multiproof = MerkleMultiProof50 {
        aux_hashes: Vec::new(),
    };

    let (cascade_levels, final_poly) = prove_progressive_whir_cascade(
        cur_poly,
        &zeta,
        &PUBLIC_WEIGHT_WHIR_STAGES,
        ProgressiveCascadeDomains {
            leaf_dom: PUB_W_FOLD_LEAF_DOM_50,
            node_dom: PUB_W_FOLD_NODE_DOM_50,
        },
        true,
        |s0_cols, tr_cb| {
            s0_col_vals = Vec::with_capacity(s0_cols.len() * sh.usable_rows);
            for &c_idx in s0_cols {
                for r in 0..sh.usable_rows {
                    let v = weights.row_evals[r].as_ref().map_or(0u32, |ev| ev[c_idx]);
                    s0_col_vals.push(v);
                }
            }
            s0_multiproof = MerkleMultiProof50::build(&weights.tree0, s0_cols);
            let mut pk = Vec::new();
            pack_bb_31b(&s0_col_vals, &mut pk);
            tr_cb.absorb_bytes(b"pubw_s0_cols", &pk);
        },
        tr,
    );

    PublicWeightOpeningProof24L {
        row_sc_rounds,
        col_sc_rounds,
        u_eval_at_zeta,
        u_prox_at_zeta,
        s0_col_vals,
        s0_multiproof,
        cascade_levels,
        final_poly,
    }
}

pub fn verify_public_weight_whir_24l(
    root: &Digest400,
    sh: &PublicWeightWhirShape24L,
    claims: &[PublicWeightClaim24L],
    prf: &PublicWeightOpeningProof24L,
    tr: &mut Ext10Transcript,
) -> Result<usize, String> {
    if prf.row_sc_rounds.len() != sh.mr || prf.col_sc_rounds.len() != sh.mc {
        return Err("PublicWeightOpeningProof24L round count mismatch".into());
    }
    tr.absorb_digest50(b"pubw_root", root);
    tr.absorb_bytes(b"pubw_shape", &sh.tag_bytes());
    tr.absorb_u32(b"pubw_ncl", claims.len() as u32);
    for cl in claims {
        tr.absorb_u32(b"pubw_nterms", cl.terms.len() as u32);
        for (st_id, pt, w) in &cl.terms {
            tr.absorb_u32(b"pubw_stid", *st_id as u32);
            tr.absorb_ext10_slice(b"pubw_pt", pt);
            tr.absorb_ext10(b"pubw_wt", *w);
        }
        tr.absorb_ext10(b"pubw_rhs", cl.rhs);
    }
    let beta = tr.squeeze_ext10(b"pubw_beta", true);
    let mut running = Ext10::ZERO;
    let mut beta_pows = Vec::with_capacity(claims.len());
    let mut b_pw = Ext10::ONE;
    for cl in claims {
        running = running.add(b_pw.mul(cl.rhs));
        beta_pows.push(b_pw);
        b_pw = b_pw.mul(beta);
    }

    let mut r_row = Vec::with_capacity(sh.mr);
    for (i, poly) in prf.row_sc_rounds.iter().enumerate() {
        let p0 = poly[0];
        let p1 = poly[0].add(poly[1]).add(poly[2]);
        if p0.add(p1) != running {
            return Err(format!("PublicWeight row sumcheck round {i} failed"));
        }
        tr.absorb_ext10_slice(b"pubw_rsc", poly);
        let ch = tr.squeeze_ext10(b"pubw_rz", true);
        r_row.push(ch);
        running = eval_poly_ext10(poly, ch);
    }

    let mut zeta = Vec::with_capacity(sh.mc);
    for (i, poly) in prf.col_sc_rounds.iter().enumerate() {
        let p0 = poly[0];
        let p1 = poly[0].add(poly[1]).add(poly[2]);
        if p0.add(p1) != running {
            return Err(format!("PublicWeight col sumcheck round {i} failed"));
        }
        tr.absorb_ext10_slice(b"pubw_csc", poly);
        let ch = tr.squeeze_ext10(b"pubw_cz", true);
        zeta.push(ch);
        running = eval_poly_ext10(poly, ch);
    }

    let mut z_full = Vec::with_capacity(sh.mc + sh.mr);
    z_full.extend_from_slice(&zeta);
    z_full.extend_from_slice(&r_row);
    let m_bits = sh.mc + sh.mr;
    let claim_evs: Result<Vec<Ext10>, String> = claims
        .par_iter()
        .enumerate()
        .map(|(q_idx, cl)| {
            let bp = beta_pows[q_idx];
            let mut acc = Ext10::ZERO;
            for (st_id, pt, w) in &cl.terms {
                if *st_id >= sh.subtables.len() {
                    return Err("PublicWeight subtable OOB".into());
                }
                let st = sh.subtables[*st_id];
                if pt.len() != st.m_vars {
                    return Err("PublicWeight point len mismatch".into());
                }
                let prefix = st.base_cell >> st.m_vars;
                let mut ev = bp.mul(*w);
                for (b, &pb) in pt.iter().enumerate() {
                    ev = ev.mul(eq_lin_ext10(pb, z_full[b]));
                }
                for (b, &zb) in z_full.iter().enumerate().take(m_bits).skip(st.m_vars) {
                    let bit = (prefix >> (b - st.m_vars)) & 1;
                    ev = ev.mul(if bit == 1 { zb } else { Ext10::ONE.sub(zb) });
                }
                acc = acc.add(ev);
            }
            Ok(acc)
        })
        .collect();
    let v_at_zeta = claim_evs?
        .into_iter()
        .fold(Ext10::ZERO, |acc, v| acc.add(v));
    if running != v_at_zeta.mul(prf.u_eval_at_zeta) {
        return Err("PublicWeight col sumcheck terminal check failed".into());
    }

    tr.absorb_ext10(b"pubw_uez", prf.u_eval_at_zeta);
    let gammas = tr.squeeze_ext10_vec(b"pubw_gammas", sh.usable_rows, true);
    tr.absorb_ext10(b"pubw_uprz", prf.u_prox_at_zeta);
    let th_ev = tr.squeeze_ext10(b"pubw_thev", true);

    let eq_row = build_eq_table_lsb_ext10(&r_row);
    let mut w_row = Vec::with_capacity(sh.usable_rows);
    for (r, &eq_rv) in eq_row.iter().enumerate().take(sh.usable_rows) {
        w_row.push(gammas[r].add(th_ev.mul(eq_rv)));
    }
    let f0_at_zeta = prf.u_prox_at_zeta.add(th_ev.mul(prf.u_eval_at_zeta));

    verify_progressive_whir_cascade(
        f0_at_zeta,
        &zeta,
        &PUBLIC_WEIGHT_WHIR_STAGES,
        ProgressiveCascadeDomains {
            leaf_dom: PUB_W_FOLD_LEAF_DOM_50,
            node_dom: PUB_W_FOLD_NODE_DOM_50,
        },
        &prf.cascade_levels,
        &prf.final_poly,
        |s0_cols, tr_cb| {
            if prf.s0_col_vals.len() != s0_cols.len() * sh.usable_rows {
                return Err("PublicWeight s0_col_vals count mismatch".into());
            }
            if prf.s0_col_vals.iter().any(|&v| v >= P_U32) {
                return Err("non-canonical BabyBear element in PublicWeight s0_col_vals".into());
            }
            let mut pk = Vec::new();
            pack_bb_31b(&prf.s0_col_vals, &mut pk);
            tr_cb.absorb_bytes(b"pubw_s0_cols", &pk);

            let leaf_hashes: Vec<Digest400> = (0..s0_cols.len())
                .into_par_iter()
                .map(|ui| {
                    let col = &prf.s0_col_vals[ui * sh.usable_rows..(ui + 1) * sh.usable_rows];
                    hash_pub_w_col_cshake50(s0_cols[ui], col)
                })
                .collect();
            let int_h = prf
                .s0_multiproof
                .verify_counted(
                    PUB_W_S0_NODE_DOM_50,
                    &PUB_WEIGHT_TREE_NONCE,
                    root,
                    sh.n0,
                    s0_cols,
                    &leaf_hashes,
                )
                .ok_or_else(|| "PublicWeight Stage-0 Merkle multiproof failed".to_string())?;

            let evals: Vec<Ext10> = (0..s0_cols.len())
                .into_par_iter()
                .map(|ui| {
                    let col = &prf.s0_col_vals[ui * sh.usable_rows..(ui + 1) * sh.usable_rows];
                    dot_ext10_bb(&w_row, col)
                })
                .collect();
            let map: BTreeMap<usize, Ext10> = s0_cols.iter().copied().zip(evals).collect();
            Ok((map, s0_cols.len() + int_h))
        },
        tr,
    )
}

// ================================================================================================
// §5. Exact `f32` Reference Forward Pass (24 Layers) & Tamper Specification
// ================================================================================================

#[derive(Clone, Debug)]
pub struct F32Reference24LResult {
    pub top1_token_id: u32,
    pub top1_logit: f32,
    pub logits: Vec<f32>,
}

pub fn execute_f32_reference_24l(
    safetensors_path: impl AsRef<Path>,
    prompt_tokens: &[u32; FULL_24L_SEQ_LEN],
) -> Result<F32Reference24LResult, String> {
    let mmap = MmapSafetensors::open(safetensors_path)?;
    let (_, emb_w) = mmap.read_f32("model.language_model.embed_tokens.weight")?;
    let mut h = vec![0.0f32; FULL_24L_SEQ_LEN * D_MODEL];
    for (t, &tid) in prompt_tokens.iter().enumerate() {
        let tid_u = tid as usize;
        if tid_u >= VOCAB_SIZE {
            return Err("token ID out of vocab".into());
        }
        h[t * D_MODEL..(t + 1) * D_MODEL]
            .copy_from_slice(&emb_w[tid_u * D_MODEL..(tid_u + 1) * D_MODEL]);
    }

    let rmsnorm_f32 = |x: &[f32], dim: usize, gain: &[f32], plus_one: bool| -> Vec<f32> {
        let rows = x.len() / dim;
        let mut out = vec![0.0f32; x.len()];
        for r in 0..rows {
            let xr = &x[r * dim..(r + 1) * dim];
            let ms: f32 = xr.iter().map(|&v| v * v).sum::<f32>() / (dim as f32);
            let inv = 1.0 / (ms + 1e-6).sqrt();
            for d in 0..dim {
                let g = if plus_one { 1.0 + gain[d] } else { gain[d] };
                out[r * dim + d] = xr[d] * inv * g;
            }
        }
        out
    };

    let matmul_f32 = |x: &[f32], seq: usize, in_d: usize, w: &[f32], out_d: usize| -> Vec<f32> {
        let mut y = vec![0.0f32; seq * out_d];
        y.par_chunks_mut(out_d).enumerate().for_each(|(t, yr)| {
            let xr = &x[t * in_d..(t + 1) * in_d];
            for j in 0..out_d {
                let wr = &w[j * in_d..(j + 1) * in_d];
                yr[j] = xr.iter().zip(wr.iter()).map(|(&a, &b)| a * b).sum();
            }
        });
        y
    };

    for l in 0..NUM_LAYERS {
        let pfx = format!("model.language_model.layers.{l}");
        let (_, ln1_w) = mmap.read_f32(&format!("{pfx}.input_layernorm.weight"))?;
        let (_, ln2_w) = mmap.read_f32(&format!("{pfx}.post_attention_layernorm.weight"))?;
        let x1 = rmsnorm_f32(&h, D_MODEL, &ln1_w, true);

        let attn_out = if l % 4 != 3 {
            let (_, w_qkv) = mmap.read_f32(&format!("{pfx}.linear_attn.in_proj_qkv.weight"))?;
            let (_, w_z) = mmap.read_f32(&format!("{pfx}.linear_attn.in_proj_z.weight"))?;
            let (_, w_b) = mmap.read_f32(&format!("{pfx}.linear_attn.in_proj_b.weight"))?;
            let (_, w_a) = mmap.read_f32(&format!("{pfx}.linear_attn.in_proj_a.weight"))?;
            let (_, w_o) = mmap.read_f32(&format!("{pfx}.linear_attn.out_proj.weight"))?;
            let (_, cw) = mmap.read_f32(&format!("{pfx}.linear_attn.conv1d.weight"))?;
            let (_, dt) = mmap.read_f32(&format!("{pfx}.linear_attn.dt_bias"))?;
            let (_, alog) = mmap.read_f32(&format!("{pfx}.linear_attn.A_log"))?;
            let (_, yn_w) = mmap.read_f32(&format!("{pfx}.linear_attn.norm.weight"))?;

            let qkv = matmul_f32(&x1, FULL_24L_SEQ_LEN, D_MODEL, &w_qkv, GDN_QKV_DIM);
            let z = matmul_f32(&x1, FULL_24L_SEQ_LEN, D_MODEL, &w_z, 2048);
            let b = matmul_f32(&x1, FULL_24L_SEQ_LEN, D_MODEL, &w_b, GDN_H);
            let a = matmul_f32(&x1, FULL_24L_SEQ_LEN, D_MODEL, &w_a, GDN_H);

            let mut conv = vec![0.0f32; FULL_24L_SEQ_LEN * GDN_QKV_DIM];
            for t in 0..FULL_24L_SEQ_LEN {
                for c in 0..GDN_QKV_DIM {
                    let mut acc = 0.0f32;
                    for kw in 0..4 {
                        if t + kw >= 3 {
                            acc += qkv[(t + kw - 3) * GDN_QKV_DIM + c] * cw[c * 4 + kw];
                        }
                    }
                    conv[t * GDN_QKV_DIM + c] = acc / (1.0 + (-acc).exp());
                }
            }
            let mut state = vec![0.0f32; GDN_H * GDN_D * GDN_D];
            let mut yf = vec![0.0f32; FULL_24L_SEQ_LEN * 2048];
            let inv_sqrt_d = 1.0 / (GDN_D as f32).sqrt();
            for t in 0..FULL_24L_SEQ_LEN {
                let row = &conv[t * GDN_QKV_DIM..(t + 1) * GDN_QKV_DIM];
                for hi in 0..GDN_H {
                    let qs = &row[hi * GDN_D..(hi + 1) * GDN_D];
                    let ks = &row[2048 + hi * GDN_D..2048 + (hi + 1) * GDN_D];
                    let vs = &row[4096 + hi * GDN_D..4096 + (hi + 1) * GDN_D];
                    let qn_inv =
                        inv_sqrt_d / (qs.iter().map(|&v| v * v).sum::<f32>() + 1e-6).sqrt();
                    let kn_inv = 1.0 / (ks.iter().map(|&v| v * v).sum::<f32>() + 1e-6).sqrt();
                    let beta = 1.0 / (1.0 + (-b[t * GDN_H + hi]).exp());
                    let sp = (1.0 + (a[t * GDN_H + hi] + dt[hi]).exp()).ln();
                    let alpha = (-alog[hi].exp() * sp).exp();
                    let st = &mut state[hi * GDN_D * GDN_D..(hi + 1) * GDN_D * GDN_D];
                    for v in st.iter_mut() {
                        *v *= alpha;
                    }
                    let mut sk = [0.0f32; GDN_D];
                    for dv in 0..GDN_D {
                        let mut s = 0.0f32;
                        for dk in 0..GDN_D {
                            s += st[dv * GDN_D + dk] * (ks[dk] * kn_inv);
                        }
                        sk[dv] = beta * (vs[dv] - s);
                    }
                    for dv in 0..GDN_D {
                        let mut yv = 0.0f32;
                        for dk in 0..GDN_D {
                            st[dv * GDN_D + dk] += sk[dv] * (ks[dk] * kn_inv);
                            yv += st[dv * GDN_D + dk] * (qs[dk] * qn_inv);
                        }
                        yf[t * 2048 + hi * GDN_D + dv] = yv;
                    }
                }
            }
            let y_norm = rmsnorm_f32(&yf, GDN_D, &yn_w, false);
            let gated: Vec<f32> = y_norm
                .iter()
                .zip(z.iter())
                .map(|(&yn, &zv)| yn * (zv / (1.0 + (-zv).exp())))
                .collect();
            matmul_f32(&gated, FULL_24L_SEQ_LEN, 2048, &w_o, D_MODEL)
        } else {
            let (_, w_q) = mmap.read_f32(&format!("{pfx}.self_attn.q_proj.weight"))?;
            let (_, w_k) = mmap.read_f32(&format!("{pfx}.self_attn.k_proj.weight"))?;
            let (_, w_v) = mmap.read_f32(&format!("{pfx}.self_attn.v_proj.weight"))?;
            let (_, w_o) = mmap.read_f32(&format!("{pfx}.self_attn.o_proj.weight"))?;
            let (_, qn_w) = mmap.read_f32(&format!("{pfx}.self_attn.q_norm.weight"))?;
            let (_, kn_w) = mmap.read_f32(&format!("{pfx}.self_attn.k_norm.weight"))?;

            let qg = matmul_f32(&x1, FULL_24L_SEQ_LEN, D_MODEL, &w_q, 4096);
            let kr = matmul_f32(&x1, FULL_24L_SEQ_LEN, D_MODEL, &w_k, 512);
            let vr = matmul_f32(&x1, FULL_24L_SEQ_LEN, D_MODEL, &w_v, 512);
            let mut q_only = vec![0.0f32; FULL_24L_SEQ_LEN * GQA_HQ * GQA_DH];
            let mut gate = vec![0.0f32; FULL_24L_SEQ_LEN * 2048];
            for t in 0..FULL_24L_SEQ_LEN {
                for hq in 0..GQA_HQ {
                    q_only[(t * GQA_HQ + hq) * GQA_DH..(t * GQA_HQ + hq + 1) * GQA_DH]
                        .copy_from_slice(&qg[t * 4096 + hq * 512..t * 4096 + hq * 512 + GQA_DH]);
                    gate[(t * GQA_HQ + hq) * GQA_DH..(t * GQA_HQ + hq + 1) * GQA_DH]
                        .copy_from_slice(
                            &qg[t * 4096 + hq * 512 + GQA_DH..t * 4096 + (hq + 1) * 512],
                        );
                }
            }
            let mut qh = rmsnorm_f32(&q_only, GQA_DH, &qn_w, true);
            let mut kh = rmsnorm_f32(&kr, GQA_DH, &kn_w, true);
            for t in 0..FULL_24L_SEQ_LEN {
                for pair in 0..32 {
                    let freq = 1.0 / 10_000_000.0_f32.powf((2 * pair) as f32 / 64.0);
                    let (cs, sn) = ((t as f32 * freq).cos(), (t as f32 * freq).sin());
                    for hq in 0..GQA_HQ {
                        let b = (t * GQA_HQ + hq) * GQA_DH;
                        let (xa, xb) = (qh[b + pair], qh[b + 32 + pair]);
                        qh[b + pair] = xa * cs - xb * sn;
                        qh[b + 32 + pair] = xb * cs + xa * sn;
                    }
                    for hk in 0..GQA_HKV {
                        let b = (t * GQA_HKV + hk) * GQA_DH;
                        let (ka, kb) = (kh[b + pair], kh[b + 32 + pair]);
                        kh[b + pair] = ka * cs - kb * sn;
                        kh[b + 32 + pair] = kb * cs + ka * sn;
                    }
                }
            }
            let mut aoh = vec![0.0f32; FULL_24L_SEQ_LEN * 2048];
            for hq in 0..GQA_HQ {
                let hk = hq / 4;
                for ti in 0..FULL_24L_SEQ_LEN {
                    let qt = &qh[(ti * GQA_HQ + hq) * GQA_DH..(ti * GQA_HQ + hq + 1) * GQA_DH];
                    let mut sc = vec![0.0f32; ti + 1];
                    let mut mx = f32::NEG_INFINITY;
                    for (tj, sc_slot) in sc.iter_mut().enumerate() {
                        let kt =
                            &kh[(tj * GQA_HKV + hk) * GQA_DH..(tj * GQA_HKV + hk + 1) * GQA_DH];
                        let d: f32 =
                            kt.iter().zip(qt.iter()).map(|(&a, &b)| a * b).sum::<f32>() / 16.0;
                        *sc_slot = d;
                        if d > mx {
                            mx = d;
                        }
                    }
                    let mut zsum = 0.0f32;
                    for s in &mut sc {
                        *s = (*s - mx).exp();
                        zsum += *s;
                    }
                    let dst =
                        &mut aoh[(ti * GQA_HQ + hq) * GQA_DH..(ti * GQA_HQ + hq + 1) * GQA_DH];
                    for (tj, &prob) in sc.iter().enumerate() {
                        let p = prob / zsum;
                        let vt =
                            &vr[(tj * GQA_HKV + hk) * GQA_DH..(tj * GQA_HKV + hk + 1) * GQA_DH];
                        for d in 0..GQA_DH {
                            dst[d] += p * vt[d];
                        }
                    }
                }
            }
            let ao_g: Vec<f32> = aoh
                .iter()
                .zip(gate.iter())
                .map(|(&a, &g)| a / (1.0 + (-g).exp()))
                .collect();
            matmul_f32(&ao_g, FULL_24L_SEQ_LEN, 2048, &w_o, D_MODEL)
        };

        for (hv, &av) in h.iter_mut().zip(attn_out.iter()) {
            *hv += av;
        }
        let x2 = rmsnorm_f32(&h, D_MODEL, &ln2_w, true);
        let (_, w_gate) = mmap.read_f32(&format!("{pfx}.mlp.gate_proj.weight"))?;
        let (_, w_up) = mmap.read_f32(&format!("{pfx}.mlp.up_proj.weight"))?;
        let (_, w_down) = mmap.read_f32(&format!("{pfx}.mlp.down_proj.weight"))?;
        let gf = matmul_f32(&x2, FULL_24L_SEQ_LEN, D_MODEL, &w_gate, D_FF);
        let uf = matmul_f32(&x2, FULL_24L_SEQ_LEN, D_MODEL, &w_up, D_FF);
        let sw: Vec<f32> = gf
            .iter()
            .zip(uf.iter())
            .map(|(&g, &u)| (g / (1.0 + (-g).exp())) * u)
            .collect();
        let mlp_out = matmul_f32(&sw, FULL_24L_SEQ_LEN, D_FF, &w_down, D_MODEL);
        for (hv, &mv) in h.iter_mut().zip(mlp_out.iter()) {
            *hv += mv;
        }
    }

    let (_, fn_w) = mmap.read_f32("model.language_model.norm.weight")?;
    let hf = rmsnorm_f32(&h, D_MODEL, &fn_w, true);
    let last_h = &hf[(FULL_24L_SEQ_LEN - 1) * D_MODEL..FULL_24L_SEQ_LEN * D_MODEL];
    let logits: Vec<f32> = emb_w
        .par_chunks_exact(D_MODEL)
        .map(|wr| last_h.iter().zip(wr.iter()).map(|(&a, &b)| a * b).sum())
        .collect();
    let mut best_id = 0u32;
    let mut best_val = f32::NEG_INFINITY;
    for (idx, &v) in logits.iter().enumerate() {
        if v > best_val {
            best_val = v;
            best_id = idx as u32;
        }
    }
    Ok(F32Reference24LResult {
        top1_token_id: best_id,
        top1_logit: best_val,
        logits,
    })
}

/// Mandatory 8-way adversarial tamper kinds proving ZERO layers/links are skipped!
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Full24LayerTamperKind {
    /// (1) `+1` flip in `embed_tokens` `h_in[0]` (`ST_H_CARRY[b=0]`).
    EmbedTokensHIn0,
    /// (2) `+1` flip in Layer `0` GDN WY `U_wy`.
    Layer0GdnWyUwy,
    /// (3) `+1` flip in Layer `3` GQA `Q K^T` / `RoPE` / softmax (`qh_r` -> `sc_q8` -> `p_sm`).
    Layer3GqaQkRopeSoftmax,
    /// (4) `+1` flip in Layer `11` (`q_idx = 2`) GQA `O_proj` output.
    Layer11GqaOProj,
    /// (5) `+1` flip in Layer `14` SwiGLU `down_proj` output (`!= swiglu · W_down[14]`, keeping all local `RMSNorm`/`SiLU`/`WY` valid!).
    Layer14SwiGluSiluDownProj,
    /// (5b) `+1` flip in Layer `14` SwiGLU multiplication quotient (`sw != gs * up / 512`).
    Layer14SwiGluMul,
    /// (5c) `+1` flip in Layer `14` `SiLU` LUT output (`gs + 1`, keeping downstream `sw = (gs+1)*up/512`, `down_proj`, and Layers `15..23` locally consistent!).
    Layer14SwiGluSiluLut,
    /// (6) Cross-layer splice `h_out[7] != h_in[8]` (Layers `0..=7` AND Layers `8..=23` internally valid!).
    CrossLayerSpliceL7ToL8,
    /// (7) `+1` flip in Layer `22` pre-attention RMSNorm scale (`rho`).
    Layer22RmsNormScale,
    /// (8) `+1` flip in final `lm_head` argmax token claim (`emitted_next_token_id`).
    FinalLmHeadArgmaxToken,
}

// ================================================================================================
// §6. Online Witness Generation, Virtual Range/LUT Consolidation, & Super-Matrix Layout
// ================================================================================================

// Matrix 0 (`GDN` 18-layer super-matrix, `38` subtables):
const M0_QKV: usize = 0; // 22: [c: 8192, t: 16, g: 32]
const M0_REM_QKV: usize = 1; // 22
const M0_CONV_PRE: usize = 2; // 22: [c: 8192, t: 16, g: 32]
const M0_REM_CONV: usize = 3; // 22
const M0_CONV_SILU: usize = 4; // 22: [d: 128, h: 16, sec: 4, t: 16, g: 32]
const M0_Z_PROJ: usize = 5; // 20: [k: 2048, t: 16, g: 32]
const M0_REM_Z: usize = 6; // 20
const M0_Z_SILU: usize = 7; // 20
const M0_GATED: usize = 8; // 20
const M0_REM_GATED: usize = 9; // 20
const M0_V_BETA: usize = 10; // 20: [d: 128, h: 16, t: 16, g: 32]
const M0_REM_VBETA: usize = 11; // 20
const M0_U_WY: usize = 12; // 20: [d: 128, h: 16, t: 16, g: 32]
const M0_REM_UWY: usize = 13; // 20
const M0_Y_WY: usize = 14; // 20: [d: 128, h: 16, t: 16, g: 32]
const M0_REM_YWY: usize = 15; // 20
const M0_ATTN_OUT: usize = 16; // 19: [d: 1024, t: 16, g: 32]
const M0_REM_OUT: usize = 17; // 19
const M0_GAMMA: usize = 18; // 17: [h: 16, i: 16, j: 16, g: 32]
const M0_REM_GAMMA: usize = 19; // 17
const M0_DKK: usize = 20; // 17: [h: 16, i: 16, j: 16, g: 32]
const M0_REM_DKK: usize = 21; // 17
const M0_BG: usize = 22; // 17
const M0_REM_BG: usize = 23; // 17
const M0_L_WY: usize = 24; // 17
const M0_REM_LWY: usize = 25; // 17
const M0_DQK: usize = 26; // 17
const M0_REM_DQK: usize = 27; // 17
const M0_A_WY: usize = 28; // 17
const M0_REM_AWY: usize = 29; // 17
const M0_B_PROJ: usize = 30; // 13: [h: 16, t: 16, g: 32]
const M0_REM_B: usize = 31; // 13
const M0_A_PROJ: usize = 32; // 13
const M0_REM_A: usize = 33; // 13
const M0_BETA_Q10: usize = 34; // 13
const M0_SP_IN: usize = 35; // 13
const M0_SP_Q8: usize = 36; // 13
const M0_G_EXP: usize = 37; // 13
const M0_REM_GEXP: usize = 38; // 13
const M0_ALPHA_Q12: usize = 39; // 13
const M0_COUNT: usize = 40;

// Matrix 1 (`GQA` 6-layer super-matrix, `30` subtables):
const M1_Q_RAW: usize = 0; // 18: [dh: 256, hq: 8, t: 16, q: 8]
const M1_REM_Q: usize = 1; // 18
const M1_GATE: usize = 2; // 18
const M1_REM_GATE: usize = 3; // 18
const M1_QH_R: usize = 4; // 18
const M1_REM_ROPE_Q: usize = 5; // 18
const M1_AO_H: usize = 6; // 18
const M1_REM_AOH: usize = 7; // 18
const M1_SIG_GATE: usize = 8; // 18
const M1_AO_G: usize = 9; // 18
const M1_REM_AOG: usize = 10; // 18
const M1_ATTN_OUT: usize = 11; // 17: [d: 1024, t: 16, q: 8]
const M1_REM_OUT: usize = 12; // 17
const M1_K_RAW: usize = 13; // 16: [dh: 256, hkv: 2, t: 16, q: 8]
const M1_REM_K: usize = 14; // 16
const M1_V_PROJ: usize = 15; // 16
const M1_REM_V: usize = 16; // 16
const M1_KH_R: usize = 17; // 16
const M1_REM_ROPE_K: usize = 18; // 16
const M1_SC_Q8: usize = 19; // 14: [tj: 16, ti: 16, hq: 8, q: 8]
const M1_REM_SC: usize = 20; // 14
const M1_SEL_MAX: usize = 21; // 14
const M1_U_SM: usize = 22; // 14
const M1_E_SM_RAW: usize = 23; // 14
const M1_E_SM: usize = 24; // 14
const M1_P_SM: usize = 25; // 14
const M1_REM_PSM: usize = 26; // 14
const M1_DIFF_PSM: usize = 27; // 14
const M1_M_MAX: usize = 28; // 10: [ti: 16, hq: 8, q: 8]
const M1_Z_SM: usize = 29; // 10: [1..=65536] on active rows
const M1_Z_SM_M1: usize = 30; // 10: `Z_SM - 1` in `[0, 65536)` on active rows (`q < 6`), `0` on `q >= 6`
const M1_COUNT: usize = 31;

// Matrix 2 (`24L Residual Continuity + 24L SwiGLU MLP + Final Logits + D1b Mults + GMaskExt4`):
const M2_MLP_GATE: usize = 0; // 21: [j: 4096, t: 16, l: 32]
const M2_REM_GATE: usize = 1; // 21
const M2_MLP_UP: usize = 2; // 21
const M2_REM_UP: usize = 3; // 21
const M2_GATE_SILU: usize = 4; // 21
const M2_SWIGLU: usize = 5; // 21
const M2_REM_SWIGLU: usize = 6; // 21
const M2_H_CARRY: usize = 7; // 19: [d: 1024, t: 16, b: 32] (`b=0`: embed, `b=l+1`: `h_out[l]`)
const M2_H_IN: usize = 8; // 19: [d: 1024, t: 16, b: 32] (`b=l`: `h_in[l]`, `b=24`: `final_in`)
const M2_H_MID: usize = 9; // 19: [d: 1024, t: 16, l: 32]
const M2_MLP_OUT: usize = 10; // 19: [d: 1024, t: 16, l: 32]
const M2_REM_MLPOUT: usize = 11; // 19
const M2_LOGITS: usize = 12; // 18: [v: 262144]
const M2_REM_LOGITS: usize = 13; // 18
const M2_DIFF_ARGMAX: usize = 14; // 18
const M2_MULT_RSQRT: usize = 15; // 17 (131,072)
const M2_MULT_RANGE0: usize = 16; // 16 (65,536)
const M2_MULT_RANGE1: usize = 17; // 16 (65,536)
const M2_MULT_RANGE2: usize = 18; // 16 (65,536)
const M2_MULT_SILU: usize = 19; // 15 (32,768)
const M2_MULT_SIG: usize = 20; // 15 (32,768)
const M2_MULT_SP: usize = 21; // 15 (32,768)
const M2_MULT_EXPNEG: usize = 22; // 15 (32,768)
const M2_GM_LIMB0: usize = 23; // 12 (4,096)
const M2_GM_LIMB1: usize = 24; // 12
const M2_GM_LIMB2: usize = 25; // 12
const M2_GM_LIMB3: usize = 26; // 12
const M2_COUNT: usize = 27;

// Matrix 3 (`All RMSNorms: 3 groups × 22 subtables = 66 subtables`):
// Per group `g_rms in {0: Norm1024, 1: NormGdn128, 2: NormGqa256}`, base = `g_rms * 22`:
const RGRP_SQLO: usize = 0; // m_full
const RGRP_SQHI: usize = 1; // m_full
const RGRP_RSQ: usize = 2; // m_full
const RGRP_UQ9: usize = 3; // m_full
const RGRP_RU: usize = 4; // m_full
const RGRP_YOUT: usize = 5; // m_full
const RGRP_RY: usize = 6; // m_full
const RGRP_B128_LO: usize = 7; // m_full - 4
const RGRP_B128_HI: usize = 8; // m_full - 4
const RGRP_RB128: usize = 9; // m_full - 4
const RGRP_MS_LO: usize = 10; // m_row
const RGRP_MS_HI: usize = 11; // m_row
const RGRP_RMS: usize = 12; // m_row
const RGRP_POW4: usize = 13; // m_row
const RGRP_POW2: usize = 14; // m_row
const RGRP_HPOW2: usize = 15; // m_row
const RGRP_UMS: usize = 16; // m_row
const RGRP_RMLUT: usize = 17; // m_row
const RGRP_RNORM: usize = 18; // m_row
const RGRP_DIFF_NORM: usize = 19; // m_row
const RGRP_RHO_LO: usize = 20; // m_row
const RGRP_RHO_HI: usize = 21; // m_row
const RGRP_RRHO: usize = 22; // m_row
const RGRP_DIFF_RHO: usize = 23; // m_row
const RGRP_STRIDE: usize = 24;
const M3_COUNT: usize = 3 * RGRP_STRIDE; // 72

#[derive(Clone, Copy, Debug)]
struct RmsGroupCfg {
    grp: usize,
    log_d: usize,
    m_row: usize,
    gain_div: i64,
    wst_gain: usize,
}

const RMS_CFGS: [RmsGroupCfg; 3] = [
    // Group 0: `Norm1024`: `[d: 1024, t: 16, slot: 64]` (`m_row = 10`, `m_full = 20`)
    RmsGroupCfg {
        grp: 0,
        log_d: 10,
        m_row: 10,
        gain_div: 1024,
        wst_gain: WST_NORM1024,
    },
    // Group 1: `NormGdn128`: `[d: 128, h: 16, t: 16, gk: 64]` (`m_row = 14`, `m_full = 21`)
    RmsGroupCfg {
        grp: 1,
        log_d: 7,
        m_row: 14,
        gain_div: 1024,
        wst_gain: WST_NORM_GDN128,
    },
    // Group 2: `NormGqa256`: `[d: 256, hslot: 16, t: 16, q: 8]` (`m_row = 11`, `m_full = 19`)
    RmsGroupCfg {
        grp: 2,
        log_d: 8,
        m_row: 11,
        gain_div: 2048,
        wst_gain: WST_NORM_GQA256,
    },
];

#[derive(Clone, Copy)]
struct RmsRowTarget {
    cfg: RmsGroupCfg,
    row_idx: usize,
    w_slot: usize,
    tamper_rho_plus1: bool,
}

fn fill_rmsnorm_row(
    m3: &mut [Vec<u32>],
    target: RmsRowTarget,
    x_row: &[i64],
    weights: &PrecomputedModelWeights24L,
    luts: &Full24LPublicLuts,
) -> Vec<i64> {
    let RmsRowTarget {
        cfg,
        row_idx,
        w_slot,
        tamper_rho_plus1,
    } = target;
    let dim = 1usize << cfg.log_d;
    assert_eq!(x_row.len(), dim);
    let base = cfg.grp * RGRP_STRIDE;
    let n_blk = dim / 16;
    let div_ms = (dim / 32) as i64;

    let mut sum_b128 = 0i64;
    for blk in 0..n_blk {
        let mut sum_sq16 = 0i64;
        for j in 0..16 {
            let d = blk * 16 + j;
            let xv = x_row[d];
            let x2 = xv * xv;
            let sq16 = x2 / 16;
            let r_sq = (x2 % 16) as u32;
            let full_idx = d + (row_idx << cfg.log_d);
            m3[base + RGRP_SQLO][full_idx] = (sq16 & 8191) as u32;
            m3[base + RGRP_SQHI][full_idx] = (sq16 >> 13) as u32;
            m3[base + RGRP_RSQ][full_idx] = r_sq;
            sum_sq16 += sq16;
        }
        let b128 = sum_sq16 / 32;
        let r_b128 = (sum_sq16 % 32) as u32;
        let blk_idx = blk + (row_idx << (cfg.log_d - 4));
        m3[base + RGRP_B128_LO][blk_idx] = (b128 & 8191) as u32;
        m3[base + RGRP_B128_HI][blk_idx] = (b128 >> 13) as u32;
        m3[base + RGRP_RB128][blk_idx] = r_b128;
        sum_b128 += b128;
    }

    let num_ms = sum_b128 + div_ms;
    let m_ms = num_ms / div_ms;
    let r_ms = (num_ms % div_ms) as u32;
    m3[base + RGRP_MS_LO][row_idx] = (m_ms & 8191) as u32;
    m3[base + RGRP_MS_HI][row_idx] = (m_ms >> 13) as u32;
    m3[base + RGRP_RMS][row_idx] = r_ms;

    let mut e = 0u8;
    while e < 7 && (m_ms >> (2 * e)) >= 16_384 {
        e += 1;
    }
    let pow4 = 1i64 << (2 * e);
    let pow2 = 1i64 << e;
    let hpow2 = if e == 0 { 0i64 } else { 1i64 << (e - 1) };
    let u_ms = m_ms >> (2 * e);
    let r_norm = m_ms - pow4 * u_ms;
    let rm = luts.rsqrt_lut[u_ms as usize] as i64;
    let mut rho = (rm + hpow2) / pow2;
    let r_rho = (rm + hpow2 - pow2 * rho) as u32;
    if tamper_rho_plus1 {
        rho += 1;
    }

    m3[base + RGRP_POW4][row_idx] = pow4 as u32;
    m3[base + RGRP_POW2][row_idx] = pow2 as u32;
    m3[base + RGRP_HPOW2][row_idx] = hpow2 as u32;
    m3[base + RGRP_UMS][row_idx] = u_ms as u32;
    m3[base + RGRP_RMLUT][row_idx] = rm as u32;
    m3[base + RGRP_RNORM][row_idx] = r_norm as u32;
    m3[base + RGRP_DIFF_NORM][row_idx] = (pow4 - 1 - r_norm) as u32;
    m3[base + RGRP_RHO_LO][row_idx] = (rho & 4095) as u32;
    m3[base + RGRP_RHO_HI][row_idx] = (rho >> 12) as u32;
    m3[base + RGRP_RRHO][row_idx] = r_rho;
    m3[base + RGRP_DIFF_RHO][row_idx] = (pow2 as u32) - 1 - r_rho;

    let mut y_out = vec![0i64; dim];
    for d in 0..dim {
        let full_idx = d + (row_idx << cfg.log_d);
        let (u_q9, r_u) = div_round_with_rem(x_row[d] * rho, 2048);
        let wg = weights.read_i64(cfg.wst_gain, d + (w_slot << cfg.log_d));
        let (yv, r_y) = div_round_with_rem(u_q9 * wg, cfg.gain_div);
        m3[base + RGRP_UQ9][full_idx] = bb_from_i64(u_q9);
        m3[base + RGRP_RU][full_idx] = r_u;
        m3[base + RGRP_YOUT][full_idx] = bb_from_i64(yv);
        m3[base + RGRP_RY][full_idx] = r_y;
        y_out[d] = yv;
    }
    y_out
}

#[derive(Clone, Copy)]
struct MatmulRowSpec {
    wst_id: usize,
    layer_offset_cells: usize,
    out_limit: usize,
    in_stride_in_wst: usize,
    out_div: i64,
}

fn matmul_witness_rows(
    x_seq: &[i64], // [seq * in_dim]
    seq: usize,
    in_dim: usize,
    weights: &PrecomputedModelWeights24L,
    spec: MatmulRowSpec,
) -> (Vec<i64>, Vec<u32>) {
    let MatmulRowSpec {
        wst_id,
        layer_offset_cells,
        out_limit,
        in_stride_in_wst,
        out_div,
    } = spec;
    let zero_buf = vec![0i16; in_dim];
    let pairs: Vec<(Vec<i64>, Vec<u32>)> = (0..seq)
        .into_par_iter()
        .map(|t| {
            let xr = &x_seq[t * in_dim..(t + 1) * in_dim];
            let mut y_t = Vec::with_capacity(out_limit);
            let mut rem_t = Vec::with_capacity(out_limit);
            for j in 0..out_limit {
                let wr = weights.row_slice_i16(
                    wst_id,
                    layer_offset_cells + j * in_stride_in_wst,
                    in_dim,
                    &zero_buf,
                );
                let mut acc = 0i64;
                for d in 0..in_dim {
                    acc += xr[d] * (wr[d] as i64);
                }
                let (yv, rv) = div_round_with_rem(acc, out_div);
                y_t.push(yv);
                rem_t.push(rv);
            }
            (y_t, rem_t)
        })
        .collect();

    let mut y_all = Vec::with_capacity(seq * out_limit);
    let mut r_all = Vec::with_capacity(seq * out_limit);
    for (yt, rt) in pairs {
        y_all.extend_from_slice(&yt);
        r_all.extend_from_slice(&rt);
    }
    (y_all, r_all)
}

struct Full24LGeneratedWitness {
    m0: Vec<Vec<u32>>,
    m1: Vec<Vec<u32>>,
    m2: Vec<Vec<u32>>,
    m3: Vec<Vec<u32>>,
    emitted_token_id: u32,
    claimed_max_logit: i32,
    logits_i32: Vec<i32>,
}

fn generate_24l_witness(
    weights: &PrecomputedModelWeights24L,
    prompt_tokens: &[u32; FULL_24L_SEQ_LEN],
    tamper: Option<Full24LayerTamperKind>,
) -> Full24LGeneratedWitness {
    let luts = public_luts_24l();

    let m0_vars = [
        22, 22, 22, 22, 22, 20, 20, 20, 20, 20, 20, 20, 20, 20, 20, 20, 19, 19, 17, 17, 17, 17, 17,
        17, 17, 17, 17, 17, 17, 17, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13,
    ];
    let m1_vars = [
        18, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18, 17, 17, 16, 16, 16, 16, 16, 16, 14, 14, 14, 14,
        14, 14, 14, 14, 14, 10, 10, 10,
    ];
    let m2_vars = [
        21, 21, 21, 21, 21, 21, 21, 19, 19, 19, 19, 19, 18, 18, 18, 17, 16, 16, 16, 15, 15, 15, 15,
        12, 12, 12, 12,
    ];
    let mut m3_vars = Vec::with_capacity(M3_COUNT);
    for cfg in RMS_CFGS {
        let mf = cfg.log_d + cfg.m_row;
        let mb = mf - 4;
        let mr = cfg.m_row;
        m3_vars.extend_from_slice(&[
            mf, mf, mf, mf, mf, mf, mf, mb, mb, mb, mr, mr, mr, mr, mr, mr, mr, mr, mr, mr, mr, mr,
            mr, mr,
        ]);
    }

    let mut m0: Vec<Vec<u32>> = m0_vars.iter().map(|&v| vec![0u32; 1usize << v]).collect();
    let mut m1: Vec<Vec<u32>> = m1_vars.iter().map(|&v| vec![0u32; 1usize << v]).collect();
    let mut m2: Vec<Vec<u32>> = m2_vars.iter().map(|&v| vec![0u32; 1usize << v]).collect();
    let mut m3: Vec<Vec<u32>> = m3_vars.iter().map(|&v| vec![0u32; 1usize << v]).collect();

    // Initialize inactive rows of `Norm1024`, `NormGdn128`, `NormGqa256` with `(pow2 = 1)` so `(0, 1, 0, 0, 0)` holds everywhere!
    for cfg in RMS_CFGS {
        let base = cfg.grp * RGRP_STRIDE;
        m3[base + RGRP_POW2].fill(1);
    }
    // Initialize `Sigmoid(0) = 512`, `Softplus(0) = sp_y_bb[16384]`, `ExpNeg(0) = 4096` on padded slots:
    m0[M0_BETA_Q10].fill(512);
    m1[M1_SIG_GATE].fill(512);
    m0[M0_SP_Q8].fill(luts.sp_y_bb[16_384]);
    m0[M0_ALPHA_Q12].fill(4096);
    m1[M1_E_SM_RAW].fill(4096);

    // 1. `embed_tokens` lookup -> `h_cur [16 * 1024]`:
    let scale_emb = S_RES / S_W; // 4
    let mut h_cur = vec![0i64; FULL_24L_SEQ_LEN * D_MODEL];
    for (t, &tid) in prompt_tokens.iter().enumerate() {
        let base_v = (tid as usize) << LOG_D_MODEL;
        for d in 0..D_MODEL {
            let mut val = weights.read_i64(WST_EMBED, base_v + d) * scale_emb;
            if tamper == Some(Full24LayerTamperKind::EmbedTokensHIn0) && t == 0 && d == 0 {
                val += 1;
            }
            h_cur[t * D_MODEL + d] = val;
            m2[M2_H_CARRY][d + (t << LOG_D_MODEL)] = bb_from_i64(val);
        }
    }

    let mut gdn_ord = 0usize;
    let mut gqa_ord = 0usize;
    for l in 0..NUM_LAYERS {
        // Cross-layer handoff into `M2_H_IN[b = l]`:
        if tamper == Some(Full24LayerTamperKind::CrossLayerSpliceL7ToL8) && l == 8 {
            h_cur[0] += 1;
        }
        for t in 0..FULL_24L_SEQ_LEN {
            for d in 0..D_MODEL {
                m2[M2_H_IN][d + (t << LOG_D_MODEL) + (l << (LOG_D_MODEL + LOG_SEQ))] =
                    bb_from_i64(h_cur[t * D_MODEL + d]);
            }
        }

        // Pre-attention `RMSNorm` (`slot = l` in `Norm1024`):
        let mut x_ln1 = vec![0i64; FULL_24L_SEQ_LEN * D_MODEL];
        for t in 0..FULL_24L_SEQ_LEN {
            let row_idx = t + (l << LOG_SEQ);
            let tamper_rho =
                tamper == Some(Full24LayerTamperKind::Layer22RmsNormScale) && l == 22 && t == 0;
            let yr = fill_rmsnorm_row(
                &mut m3,
                RmsRowTarget {
                    cfg: RMS_CFGS[0],
                    row_idx,
                    w_slot: l,
                    tamper_rho_plus1: tamper_rho,
                },
                &h_cur[t * D_MODEL..(t + 1) * D_MODEL],
                weights,
                luts,
            );
            x_ln1[t * D_MODEL..(t + 1) * D_MODEL].copy_from_slice(&yr);
        }

        let mut attn_out_layer = vec![0i64; FULL_24L_SEQ_LEN * D_MODEL];
        if l % 4 != 3 {
            let g = gdn_ord;
            gdn_ord += 1;
            let (qkv, rem_qkv) = matmul_witness_rows(
                &x_ln1,
                FULL_24L_SEQ_LEN,
                D_MODEL,
                weights,
                MatmulRowSpec {
                    wst_id: WST_GDN_QKV,
                    layer_offset_cells: g << (LOG_D_MODEL + LOG_GDN_QKV_PAD),
                    out_limit: GDN_QKV_DIM,
                    in_stride_in_wst: D_MODEL,
                    out_div: S_W,
                },
            );
            let (z_proj, rem_z) = matmul_witness_rows(
                &x_ln1,
                FULL_24L_SEQ_LEN,
                D_MODEL,
                weights,
                MatmulRowSpec {
                    wst_id: WST_GDN_Z,
                    layer_offset_cells: g << (LOG_D_MODEL + 11),
                    out_limit: 2048,
                    in_stride_in_wst: D_MODEL,
                    out_div: S_W,
                },
            );
            let (b_proj, rem_b) = matmul_witness_rows(
                &x_ln1,
                FULL_24L_SEQ_LEN,
                D_MODEL,
                weights,
                MatmulRowSpec {
                    wst_id: WST_GDN_B,
                    layer_offset_cells: g << (LOG_D_MODEL + LOG_GDN_H),
                    out_limit: GDN_H,
                    in_stride_in_wst: D_MODEL,
                    out_div: S_W,
                },
            );
            let (a_proj, rem_a) = matmul_witness_rows(
                &x_ln1,
                FULL_24L_SEQ_LEN,
                D_MODEL,
                weights,
                MatmulRowSpec {
                    wst_id: WST_GDN_A,
                    layer_offset_cells: g << (LOG_D_MODEL + LOG_GDN_H),
                    out_limit: GDN_H,
                    in_stride_in_wst: D_MODEL,
                    out_div: S_W,
                },
            );

            let mut conv_silu = vec![0i64; FULL_24L_SEQ_LEN * GDN_QKV_DIM];
            for t in 0..FULL_24L_SEQ_LEN {
                for c in 0..GDN_QKV_DIM {
                    let idx22 = c + (t << LOG_GDN_QKV_PAD) + (g << (LOG_GDN_QKV_PAD + LOG_SEQ));
                    m0[M0_QKV][idx22] = bb_from_i64(qkv[t * GDN_QKV_DIM + c]);
                    m0[M0_REM_QKV][idx22] = rem_qkv[t * GDN_QKV_DIM + c];

                    let mut acc = 0i64;
                    for kw in 0..4 {
                        if t + kw >= 3 {
                            let cw = weights.read_i64(
                                WST_GDN_CONV,
                                kw + (c << 2) + (g << (2 + LOG_GDN_QKV_PAD)),
                            );
                            acc += qkv[(t + kw - 3) * GDN_QKV_DIM + c] * cw;
                        }
                    }
                    let (c_pre, r_conv) = div_round_with_rem(acc, S_W);
                    let cs = luts.silu_i64[(c_pre + 16_384) as usize];
                    m0[M0_CONV_PRE][idx22] = bb_from_i64(c_pre);
                    m0[M0_REM_CONV][idx22] = r_conv;
                    m0[M0_CONV_SILU][idx22] = bb_from_i64(cs);
                    conv_silu[t * GDN_QKV_DIM + c] = cs;
                }
            }

            // `q_n` (`gk = 3g`) & `k_n` (`gk = 3g + 1`):
            let mut q_n = vec![0i64; FULL_24L_SEQ_LEN * GDN_H * GDN_D];
            let mut k_n = vec![0i64; FULL_24L_SEQ_LEN * GDN_H * GDN_D];
            for t in 0..FULL_24L_SEQ_LEN {
                for h in 0..GDN_H {
                    let q_in: Vec<i64> = (0..GDN_D)
                        .map(|d| 2 * conv_silu[t * GDN_QKV_DIM + h * GDN_D + d])
                        .collect();
                    let k_in: Vec<i64> = (0..GDN_D)
                        .map(|d| 2 * conv_silu[t * GDN_QKV_DIM + 2048 + h * GDN_D + d])
                        .collect();
                    let row_q = h + (t << LOG_GDN_H) + ((3 * g) << (LOG_GDN_H + LOG_SEQ));
                    let row_k = h + (t << LOG_GDN_H) + ((3 * g + 1) << (LOG_GDN_H + LOG_SEQ));
                    let q_out = fill_rmsnorm_row(
                        &mut m3,
                        RmsRowTarget {
                            cfg: RMS_CFGS[1],
                            row_idx: row_q,
                            w_slot: 3 * g,
                            tamper_rho_plus1: false,
                        },
                        &q_in,
                        weights,
                        luts,
                    );
                    let k_out = fill_rmsnorm_row(
                        &mut m3,
                        RmsRowTarget {
                            cfg: RMS_CFGS[1],
                            row_idx: row_k,
                            w_slot: 3 * g + 1,
                            tamper_rho_plus1: false,
                        },
                        &k_in,
                        weights,
                        luts,
                    );
                    q_n[(t * GDN_H + h) * GDN_D..(t * GDN_H + h + 1) * GDN_D]
                        .copy_from_slice(&q_out);
                    k_n[(t * GDN_H + h) * GDN_D..(t * GDN_H + h + 1) * GDN_D]
                        .copy_from_slice(&k_out);
                }
            }

            let mut beta_q10 = [[0i64; GDN_H]; FULL_24L_SEQ_LEN];
            let mut alpha_q12 = [[0i64; GDN_H]; FULL_24L_SEQ_LEN];
            for t in 0..FULL_24L_SEQ_LEN {
                for h in 0..GDN_H {
                    let idx13 = h + (t << LOG_GDN_H) + (g << (LOG_GDN_H + LOG_SEQ));
                    let bv = b_proj[t * GDN_H + h];
                    let av = a_proj[t * GDN_H + h];
                    let bt = luts.sig_i64[(bv + 16_384) as usize];
                    let dt = weights.read_i64(WST_GDN_DT, h + (g << LOG_GDN_H));
                    let sp_in = av + dt;
                    let sp = luts.sp_i64[(sp_in + 16_384) as usize];
                    let ea = weights.read_i64(WST_GDN_ALOG, h + (g << LOG_GDN_H));
                    let (ge, r_ge) = div_round_with_rem(sp * ea, S_W);
                    let al = luts.expneg_i64[ge as usize];

                    m0[M0_B_PROJ][idx13] = bb_from_i64(bv);
                    m0[M0_REM_B][idx13] = rem_b[t * GDN_H + h];
                    m0[M0_A_PROJ][idx13] = bb_from_i64(av);
                    m0[M0_REM_A][idx13] = rem_a[t * GDN_H + h];
                    m0[M0_BETA_Q10][idx13] = bt as u32;
                    m0[M0_SP_IN][idx13] = bb_from_i64(sp_in);
                    m0[M0_SP_Q8][idx13] = sp as u32;
                    m0[M0_G_EXP][idx13] = ge as u32;
                    m0[M0_REM_GEXP][idx13] = r_ge;
                    m0[M0_ALPHA_Q12][idx13] = al as u32;
                    beta_q10[t][h] = bt;
                    alpha_q12[t][h] = al;
                }
            }

            let mut gamma = [[[0i64; FULL_24L_SEQ_LEN]; FULL_24L_SEQ_LEN]; GDN_H];
            let mut l_wy = [[[0i64; FULL_24L_SEQ_LEN]; FULL_24L_SEQ_LEN]; GDN_H];
            let mut a_wy = [[[0i64; FULL_24L_SEQ_LEN]; FULL_24L_SEQ_LEN]; GDN_H];
            for h in 0..GDN_H {
                for j in 0..FULL_24L_SEQ_LEN {
                    let (prefix, rest) = gamma[h].split_at_mut(j + 1);
                    prefix[j][j] = 512;
                    let diag_idx = h + (j << 4) + (j << 8) + (g << 12);
                    m0[M0_GAMMA][diag_idx] = 512;
                    let mut prev_gm = 512i64;
                    for (step, (gamma_row, alpha_row)) in
                        rest.iter_mut().zip(alpha_q12[j + 1..].iter()).enumerate()
                    {
                        let i = j + 1 + step;
                        let (gm, r_gm) = div_round_with_rem(prev_gm * alpha_row[h], 4096);
                        gamma_row[j] = gm;
                        prev_gm = gm;
                        let idx17 = h + (i << 4) + (j << 8) + (g << 12);
                        m0[M0_GAMMA][idx17] = gm as u32;
                        m0[M0_REM_GAMMA][idx17] = r_gm;
                    }
                }
                for i in 0..FULL_24L_SEQ_LEN {
                    for j in 0..FULL_24L_SEQ_LEN {
                        let idx17 = h + (i << 4) + (j << 8) + (g << 12);
                        let ki = &k_n[(i * GDN_H + h) * GDN_D..(i * GDN_H + h + 1) * GDN_D];
                        let kj = &k_n[(j * GDN_H + h) * GDN_D..(j * GDN_H + h + 1) * GDN_D];
                        let qi = &q_n[(i * GDN_H + h) * GDN_D..(i * GDN_H + h + 1) * GDN_D];
                        let dot_kk: i64 = ki.iter().zip(kj.iter()).map(|(&a, &b)| a * b).sum();
                        let (dkk, r_dkk) = div_round_with_rem(dot_kk, 512);
                        let (bg, r_bg) = div_round_with_rem(beta_q10[i][h] * gamma[h][i][j], 1024);
                        let dot_qk: i64 = qi.iter().zip(kj.iter()).map(|(&a, &b)| a * b).sum();
                        let (dqk, r_dqk) = div_round_with_rem(dot_qk, 724);

                        m0[M0_DKK][idx17] = bb_from_i64(dkk);
                        m0[M0_REM_DKK][idx17] = r_dkk;
                        m0[M0_BG][idx17] = bg as u32;
                        m0[M0_REM_BG][idx17] = r_bg;
                        m0[M0_DQK][idx17] = bb_from_i64(dqk);
                        m0[M0_REM_DQK][idx17] = r_dqk;

                        if i > j {
                            let (lv, r_lv) = div_round_with_rem(dkk * bg, 512);
                            l_wy[h][i][j] = lv;
                            m0[M0_L_WY][idx17] = bb_from_i64(lv);
                            m0[M0_REM_LWY][idx17] = r_lv;
                        }
                        if i >= j {
                            let (av, r_av) = div_round_with_rem(dqk * gamma[h][i][j], 512);
                            a_wy[h][i][j] = av;
                            m0[M0_A_WY][idx17] = bb_from_i64(av);
                            m0[M0_REM_AWY][idx17] = r_av;
                        }
                    }
                }
            }

            let mut u_wy = vec![0i64; FULL_24L_SEQ_LEN * GDN_H * GDN_D];
            let mut y_wy = vec![0i64; FULL_24L_SEQ_LEN * GDN_H * GDN_D];
            for h in 0..GDN_H {
                for i in 0..FULL_24L_SEQ_LEN {
                    for d in 0..GDN_D {
                        let idx20 = d + (h << 7) + (i << 11) + (g << 15);
                        let vr = conv_silu[i * GDN_QKV_DIM + 4096 + h * GDN_D + d];
                        let (vb, r_vb) = div_round_with_rem(beta_q10[i][h] * vr, 256);
                        let mut sum_lu = 0i64;
                        for j in 0..i {
                            sum_lu += l_wy[h][i][j] * u_wy[(j * GDN_H + h) * GDN_D + d];
                        }
                        let (mut uv, r_uv) = div_round_with_rem(512 * vb - sum_lu, 512);
                        if tamper == Some(Full24LayerTamperKind::Layer0GdnWyUwy)
                            && l == 0
                            && h == 0
                            && i == 1
                            && d == 0
                        {
                            uv += 1;
                        }
                        u_wy[(i * GDN_H + h) * GDN_D + d] = uv;
                        m0[M0_V_BETA][idx20] = bb_from_i64(vb);
                        m0[M0_REM_VBETA][idx20] = r_vb;
                        m0[M0_U_WY][idx20] = bb_from_i64(uv);
                        m0[M0_REM_UWY][idx20] = r_uv;
                    }
                }
                for i in 0..FULL_24L_SEQ_LEN {
                    for d in 0..GDN_D {
                        let idx20 = d + (h << 7) + (i << 11) + (g << 15);
                        let mut sum_au = 0i64;
                        for j in 0..=i {
                            sum_au += a_wy[h][i][j] * u_wy[(j * GDN_H + h) * GDN_D + d];
                        }
                        let (yv, r_yv) = div_round_with_rem(sum_au, 1024);
                        y_wy[(i * GDN_H + h) * GDN_D + d] = yv;
                        m0[M0_Y_WY][idx20] = bb_from_i64(yv);
                        m0[M0_REM_YWY][idx20] = r_yv;
                    }
                }
            }

            let mut gated = vec![0i64; FULL_24L_SEQ_LEN * 2048];
            for t in 0..FULL_24L_SEQ_LEN {
                for h in 0..GDN_H {
                    let row_y = h + (t << LOG_GDN_H) + ((3 * g + 2) << (LOG_GDN_H + LOG_SEQ));
                    let yn = fill_rmsnorm_row(
                        &mut m3,
                        RmsRowTarget {
                            cfg: RMS_CFGS[1],
                            row_idx: row_y,
                            w_slot: 3 * g + 2,
                            tamper_rho_plus1: false,
                        },
                        &y_wy[(t * GDN_H + h) * GDN_D..(t * GDN_H + h + 1) * GDN_D],
                        weights,
                        luts,
                    );
                    for (d, &yn_d) in yn.iter().enumerate() {
                        let k = h * GDN_D + d;
                        let idx20 = k + (t << 11) + (g << 15);
                        let zv = z_proj[t * 2048 + k];
                        let zs = luts.silu_i64[(zv + 16_384) as usize];
                        let (gv, r_gv) = div_round_with_rem(yn_d * zs, S_ACT);
                        m0[M0_Z_PROJ][idx20] = bb_from_i64(zv);
                        m0[M0_REM_Z][idx20] = rem_z[t * 2048 + k];
                        m0[M0_Z_SILU][idx20] = bb_from_i64(zs);
                        m0[M0_GATED][idx20] = bb_from_i64(gv);
                        m0[M0_REM_GATED][idx20] = r_gv;
                        gated[t * 2048 + k] = gv;
                    }
                }
            }

            let (ao, rem_ao) = matmul_witness_rows(
                &gated,
                FULL_24L_SEQ_LEN,
                2048,
                weights,
                MatmulRowSpec {
                    wst_id: WST_GDN_OUT,
                    layer_offset_cells: g << (11 + LOG_D_MODEL),
                    out_limit: D_MODEL,
                    in_stride_in_wst: 2048,
                    out_div: (S_ACT * S_W) / S_RES, // 32
                },
            );
            for t in 0..FULL_24L_SEQ_LEN {
                for d in 0..D_MODEL {
                    let idx19 = d + (t << LOG_D_MODEL) + (g << (LOG_D_MODEL + LOG_SEQ));
                    m0[M0_ATTN_OUT][idx19] = bb_from_i64(ao[t * D_MODEL + d]);
                    m0[M0_REM_OUT][idx19] = rem_ao[t * D_MODEL + d];
                }
            }
            attn_out_layer.copy_from_slice(&ao);
        } else {
            let q = gqa_ord;
            gqa_ord += 1;
            let (q_raw, rem_q) = matmul_witness_rows(
                &x_ln1,
                FULL_24L_SEQ_LEN,
                D_MODEL,
                weights,
                MatmulRowSpec {
                    wst_id: WST_GQA_Q,
                    layer_offset_cells: q << 21,
                    out_limit: 2048,
                    in_stride_in_wst: D_MODEL,
                    out_div: S_W,
                },
            );
            let (gate, rem_gate) = matmul_witness_rows(
                &x_ln1,
                FULL_24L_SEQ_LEN,
                D_MODEL,
                weights,
                MatmulRowSpec {
                    wst_id: WST_GQA_GATE,
                    layer_offset_cells: q << 21,
                    out_limit: 2048,
                    in_stride_in_wst: D_MODEL,
                    out_div: S_W,
                },
            );
            let (k_raw, rem_k) = matmul_witness_rows(
                &x_ln1,
                FULL_24L_SEQ_LEN,
                D_MODEL,
                weights,
                MatmulRowSpec {
                    wst_id: WST_GQA_K,
                    layer_offset_cells: q << (LOG_D_MODEL + 9),
                    out_limit: 512,
                    in_stride_in_wst: D_MODEL,
                    out_div: S_W,
                },
            );
            let (v_proj, rem_v) = matmul_witness_rows(
                &x_ln1,
                FULL_24L_SEQ_LEN,
                D_MODEL,
                weights,
                MatmulRowSpec {
                    wst_id: WST_GQA_V,
                    layer_offset_cells: q << (LOG_D_MODEL + 9),
                    out_limit: 512,
                    in_stride_in_wst: D_MODEL,
                    out_div: S_W,
                },
            );

            let mut qh_r = vec![0i64; FULL_24L_SEQ_LEN * GQA_HQ * GQA_DH];
            let mut kh_r = vec![0i64; FULL_24L_SEQ_LEN * GQA_HKV * GQA_DH];
            for t in 0..FULL_24L_SEQ_LEN {
                for hq in 0..GQA_HQ {
                    for dh in 0..GQA_DH {
                        let idx18 = dh + (hq << 8) + (t << 11) + (q << 15);
                        m1[M1_Q_RAW][idx18] = bb_from_i64(q_raw[(t * GQA_HQ + hq) * GQA_DH + dh]);
                        m1[M1_REM_Q][idx18] = rem_q[(t * GQA_HQ + hq) * GQA_DH + dh];
                        m1[M1_GATE][idx18] = bb_from_i64(gate[(t * GQA_HQ + hq) * GQA_DH + dh]);
                        m1[M1_REM_GATE][idx18] = rem_gate[(t * GQA_HQ + hq) * GQA_DH + dh];
                    }
                    let q_in: Vec<i64> = (0..GQA_DH)
                        .map(|dh| 2 * q_raw[(t * GQA_HQ + hq) * GQA_DH + dh])
                        .collect();
                    let row_idx = hq + (t << 4) + (q << 8);
                    let w_slot = hq + (q << 4);
                    let qhi = fill_rmsnorm_row(
                        &mut m3,
                        RmsRowTarget {
                            cfg: RMS_CFGS[2],
                            row_idx,
                            w_slot,
                            tamper_rho_plus1: false,
                        },
                        &q_in,
                        weights,
                        luts,
                    );
                    for pair in 0..32 {
                        let (cs, sn) = (luts.rope_cos_q10[t][pair], luts.rope_sin_q10[t][pair]);
                        let (xa, xb) = (qhi[pair], qhi[32 + pair]);
                        let (mut ra, r_ra) = div_round_with_rem(xa * cs - xb * sn, 4096);
                        let (rb, r_rb) = div_round_with_rem(xb * cs + xa * sn, 4096);
                        if tamper == Some(Full24LayerTamperKind::Layer3GqaQkRopeSoftmax)
                            && l == 3
                            && t == 0
                            && hq == 0
                            && pair == 0
                        {
                            ra += 1;
                        }
                        qh_r[(t * GQA_HQ + hq) * GQA_DH + pair] = ra;
                        qh_r[(t * GQA_HQ + hq) * GQA_DH + 32 + pair] = rb;
                        let idx_a = pair + (hq << 8) + (t << 11) + (q << 15);
                        let idx_b = (32 + pair) + (hq << 8) + (t << 11) + (q << 15);
                        m1[M1_QH_R][idx_a] = bb_from_i64(ra);
                        m1[M1_REM_ROPE_Q][idx_a] = r_ra;
                        m1[M1_QH_R][idx_b] = bb_from_i64(rb);
                        m1[M1_REM_ROPE_Q][idx_b] = r_rb;
                    }
                    for dh in GQA_ROT_DIM..GQA_DH {
                        let (rv, r_rv) = div_round_with_rem(1024 * qhi[dh], 4096);
                        qh_r[(t * GQA_HQ + hq) * GQA_DH + dh] = rv;
                        let idx18 = dh + (hq << 8) + (t << 11) + (q << 15);
                        m1[M1_QH_R][idx18] = bb_from_i64(rv);
                        m1[M1_REM_ROPE_Q][idx18] = r_rv;
                    }
                }

                for hk in 0..GQA_HKV {
                    for dh in 0..GQA_DH {
                        let idx16 = dh + (hk << 8) + (t << 9) + (q << 13);
                        m1[M1_K_RAW][idx16] = bb_from_i64(k_raw[(t * GQA_HKV + hk) * GQA_DH + dh]);
                        m1[M1_REM_K][idx16] = rem_k[(t * GQA_HKV + hk) * GQA_DH + dh];
                        m1[M1_V_PROJ][idx16] =
                            bb_from_i64(v_proj[(t * GQA_HKV + hk) * GQA_DH + dh]);
                        m1[M1_REM_V][idx16] = rem_v[(t * GQA_HKV + hk) * GQA_DH + dh];
                    }
                    let k_in: Vec<i64> = (0..GQA_DH)
                        .map(|dh| 2 * k_raw[(t * GQA_HKV + hk) * GQA_DH + dh])
                        .collect();
                    let row_idx = (8 + hk) + (t << 4) + (q << 8);
                    let w_slot = (8 + hk) + (q << 4);
                    let khi = fill_rmsnorm_row(
                        &mut m3,
                        RmsRowTarget {
                            cfg: RMS_CFGS[2],
                            row_idx,
                            w_slot,
                            tamper_rho_plus1: false,
                        },
                        &k_in,
                        weights,
                        luts,
                    );
                    for pair in 0..32 {
                        let (cs, sn) = (luts.rope_cos_q10[t][pair], luts.rope_sin_q10[t][pair]);
                        let (ka, kb) = (khi[pair], khi[32 + pair]);
                        let (ra, r_ra) = div_round_with_rem(ka * cs - kb * sn, 4096);
                        let (rb, r_rb) = div_round_with_rem(kb * cs + ka * sn, 4096);
                        kh_r[(t * GQA_HKV + hk) * GQA_DH + pair] = ra;
                        kh_r[(t * GQA_HKV + hk) * GQA_DH + 32 + pair] = rb;
                        let idx_a = pair + (hk << 8) + (t << 9) + (q << 13);
                        let idx_b = (32 + pair) + (hk << 8) + (t << 9) + (q << 13);
                        m1[M1_KH_R][idx_a] = bb_from_i64(ra);
                        m1[M1_REM_ROPE_K][idx_a] = r_ra;
                        m1[M1_KH_R][idx_b] = bb_from_i64(rb);
                        m1[M1_REM_ROPE_K][idx_b] = r_rb;
                    }
                    for dh in GQA_ROT_DIM..GQA_DH {
                        let (rv, r_rv) = div_round_with_rem(1024 * khi[dh], 4096);
                        kh_r[(t * GQA_HKV + hk) * GQA_DH + dh] = rv;
                        let idx16 = dh + (hk << 8) + (t << 9) + (q << 13);
                        m1[M1_KH_R][idx16] = bb_from_i64(rv);
                        m1[M1_REM_ROPE_K][idx16] = r_rv;
                    }
                }
            }

            let mut ao_g = vec![0i64; FULL_24L_SEQ_LEN * 2048];
            for hq in 0..GQA_HQ {
                let hk = hq / 4;
                for ti in 0..FULL_24L_SEQ_LEN {
                    let mut sc_row = [0i64; FULL_24L_SEQ_LEN];
                    let mut max_sc = i64::MIN;
                    let mut best_tj = 0usize;
                    for tj in 0..=ti {
                        let idx14 = tj + (ti << 4) + (hq << 8) + (q << 11);
                        let kt =
                            &kh_r[(tj * GQA_HKV + hk) * GQA_DH..(tj * GQA_HKV + hk + 1) * GQA_DH];
                        let qt =
                            &qh_r[(ti * GQA_HQ + hq) * GQA_DH..(ti * GQA_HQ + hq + 1) * GQA_DH];
                        let dot: i64 = kt.iter().zip(qt.iter()).map(|(&a, &b)| a * b).sum();
                        let (sc, r_sc) = div_round_with_rem(dot, 64);
                        sc_row[tj] = sc;
                        m1[M1_SC_Q8][idx14] = bb_from_i64(sc);
                        m1[M1_REM_SC][idx14] = r_sc;
                        if sc > max_sc {
                            max_sc = sc;
                            best_tj = tj;
                        }
                    }
                    let idx10 = ti + (hq << 4) + (q << 7);
                    m1[M1_M_MAX][idx10] = bb_from_i64(max_sc);
                    m1[M1_SEL_MAX][best_tj + (ti << 4) + (hq << 8) + (q << 11)] = 1;

                    let mut e_row = [0i64; FULL_24L_SEQ_LEN];
                    let mut z_sum = 0i64;
                    for tj in 0..=ti {
                        let idx14 = tj + (ti << 4) + (hq << 8) + (q << 11);
                        let u_sm = max_sc - sc_row[tj];
                        let ev = luts.expneg_i64[u_sm as usize];
                        e_row[tj] = ev;
                        z_sum += ev;
                        m1[M1_U_SM][idx14] = u_sm as u32;
                        m1[M1_E_SM_RAW][idx14] = ev as u32;
                        m1[M1_E_SM][idx14] = ev as u32;
                    }
                    m1[M1_Z_SM][idx10] = z_sum as u32;
                    m1[M1_Z_SM_M1][idx10] = (z_sum - 1) as u32;

                    let mut p_row = [0i64; FULL_24L_SEQ_LEN];
                    for tj in 0..=ti {
                        let idx14 = tj + (ti << 4) + (hq << 8) + (q << 11);
                        let num = 2048 * e_row[tj];
                        let pv = num / z_sum;
                        let r_pv = (num % z_sum) as u32;
                        p_row[tj] = pv;
                        m1[M1_P_SM][idx14] = pv as u32;
                        m1[M1_REM_PSM][idx14] = r_pv;
                        m1[M1_DIFF_PSM][idx14] = (z_sum as u32) - 1 - r_pv;
                    }

                    for dh in 0..GQA_DH {
                        let idx18 = dh + (hq << 8) + (ti << 11) + (q << 15);
                        let mut acc_v = 0i64;
                        for tj in 0..=ti {
                            acc_v += p_row[tj] * v_proj[(tj * GQA_HKV + hk) * GQA_DH + dh];
                        }
                        let (aoh, r_aoh) = div_round_with_rem(acc_v, 2048);
                        let gv = gate[(ti * GQA_HQ + hq) * GQA_DH + dh];
                        let sg = luts.sig_i64[(gv + 16_384) as usize];
                        let (aog, r_aog) = div_round_with_rem(aoh * sg, 1024);
                        m1[M1_AO_H][idx18] = bb_from_i64(aoh);
                        m1[M1_REM_AOH][idx18] = r_aoh;
                        m1[M1_SIG_GATE][idx18] = sg as u32;
                        m1[M1_AO_G][idx18] = bb_from_i64(aog);
                        m1[M1_REM_AOG][idx18] = r_aog;
                        ao_g[ti * 2048 + hq * GQA_DH + dh] = aog;
                    }
                }
            }

            let (mut ao, rem_ao) = matmul_witness_rows(
                &ao_g,
                FULL_24L_SEQ_LEN,
                2048,
                weights,
                MatmulRowSpec {
                    wst_id: WST_GQA_O,
                    layer_offset_cells: q << (11 + LOG_D_MODEL),
                    out_limit: D_MODEL,
                    in_stride_in_wst: 2048,
                    out_div: (S_ACT * S_W) / S_RES, // 32
                },
            );
            if tamper == Some(Full24LayerTamperKind::Layer11GqaOProj) && l == 11 {
                ao[0] += 1;
            }
            for t in 0..FULL_24L_SEQ_LEN {
                for d in 0..D_MODEL {
                    let idx17 = d + (t << LOG_D_MODEL) + (q << (LOG_D_MODEL + LOG_SEQ));
                    m1[M1_ATTN_OUT][idx17] = bb_from_i64(ao[t * D_MODEL + d]);
                    m1[M1_REM_OUT][idx17] = rem_ao[t * D_MODEL + d];
                }
            }
            attn_out_layer.copy_from_slice(&ao);
        }

        // Residual 1: `h_mid[l] = h_in[l] + attn_out[l]`
        for t in 0..FULL_24L_SEQ_LEN {
            for d in 0..D_MODEL {
                let hm = h_cur[t * D_MODEL + d] + attn_out_layer[t * D_MODEL + d];
                h_cur[t * D_MODEL + d] = hm;
                m2[M2_H_MID][d + (t << LOG_D_MODEL) + (l << (LOG_D_MODEL + LOG_SEQ))] =
                    bb_from_i64(hm);
            }
        }

        // Post-attention `RMSNorm` (`slot = 32 + l` in `Norm1024`):
        let mut x_ln2 = vec![0i64; FULL_24L_SEQ_LEN * D_MODEL];
        for t in 0..FULL_24L_SEQ_LEN {
            let row_idx = t + ((32 + l) << LOG_SEQ);
            let yr = fill_rmsnorm_row(
                &mut m3,
                RmsRowTarget {
                    cfg: RMS_CFGS[0],
                    row_idx,
                    w_slot: 32 + l,
                    tamper_rho_plus1: false,
                },
                &h_cur[t * D_MODEL..(t + 1) * D_MODEL],
                weights,
                luts,
            );
            x_ln2[t * D_MODEL..(t + 1) * D_MODEL].copy_from_slice(&yr);
        }

        // SwiGLU MLP:
        let (mlp_gate, rem_mg) = matmul_witness_rows(
            &x_ln2,
            FULL_24L_SEQ_LEN,
            D_MODEL,
            weights,
            MatmulRowSpec {
                wst_id: WST_MLP_GATE,
                layer_offset_cells: l << (LOG_D_MODEL + LOG_D_FF_PAD),
                out_limit: D_FF,
                in_stride_in_wst: D_MODEL,
                out_div: S_W,
            },
        );
        let (mlp_up, rem_mu) = matmul_witness_rows(
            &x_ln2,
            FULL_24L_SEQ_LEN,
            D_MODEL,
            weights,
            MatmulRowSpec {
                wst_id: WST_MLP_UP,
                layer_offset_cells: l << (LOG_D_MODEL + LOG_D_FF_PAD),
                out_limit: D_FF,
                in_stride_in_wst: D_MODEL,
                out_div: S_W,
            },
        );
        let mut swiglu_pad = vec![0i64; FULL_24L_SEQ_LEN * D_FF_PAD];
        for t in 0..FULL_24L_SEQ_LEN {
            for j in 0..D_FF {
                let idx21 = j + (t << LOG_D_FF_PAD) + (l << (LOG_D_FF_PAD + LOG_SEQ));
                let gv = mlp_gate[t * D_FF + j];
                let uv = mlp_up[t * D_FF + j];
                let mut gs = luts.silu_i64[(gv + 16_384) as usize];
                if tamper == Some(Full24LayerTamperKind::Layer14SwiGluSiluLut)
                    && l == 14
                    && t == 0
                    && j == 0
                {
                    gs += 1;
                }
                let (mut sw, r_sw) = div_round_with_rem(gs * uv, (S_ACT * S_ACT) / S_SW); // 512
                if tamper == Some(Full24LayerTamperKind::Layer14SwiGluMul)
                    && l == 14
                    && t == 0
                    && j == 0
                {
                    sw += 1;
                }
                m2[M2_MLP_GATE][idx21] = bb_from_i64(gv);
                m2[M2_REM_GATE][idx21] = rem_mg[t * D_FF + j];
                m2[M2_MLP_UP][idx21] = bb_from_i64(uv);
                m2[M2_REM_UP][idx21] = rem_mu[t * D_FF + j];
                m2[M2_GATE_SILU][idx21] = bb_from_i64(gs);
                m2[M2_SWIGLU][idx21] = bb_from_i64(sw);
                m2[M2_REM_SWIGLU][idx21] = r_sw;
                swiglu_pad[t * D_FF_PAD + j] = sw;
            }
        }
        let (mut mlp_out, rem_mo) = matmul_witness_rows(
            &swiglu_pad,
            FULL_24L_SEQ_LEN,
            D_FF_PAD,
            weights,
            MatmulRowSpec {
                wst_id: WST_MLP_DOWN,
                layer_offset_cells: l << (LOG_D_FF_PAD + LOG_D_MODEL),
                out_limit: D_MODEL,
                in_stride_in_wst: D_FF_PAD,
                out_div: (S_SW * S_W) / S_RES, // 16
            },
        );
        if tamper == Some(Full24LayerTamperKind::Layer14SwiGluSiluDownProj) && l == 14 {
            // Forge `down_proj` output (`!= swiglu · W_down[14]`) while keeping all `RMSNorm`/`SiLU`/`WY` locally valid!
            mlp_out[0] += 1;
        }

        // Residual 2: `h_out[l] = h_mid[l] + mlp_out[l]` -> written to `M2_H_CARRY[b = l + 1]`!
        for t in 0..FULL_24L_SEQ_LEN {
            for d in 0..D_MODEL {
                let idx19 = d + (t << LOG_D_MODEL) + (l << (LOG_D_MODEL + LOG_SEQ));
                m2[M2_MLP_OUT][idx19] = bb_from_i64(mlp_out[t * D_MODEL + d]);
                m2[M2_REM_MLPOUT][idx19] = rem_mo[t * D_MODEL + d];
                let hout = h_cur[t * D_MODEL + d] + mlp_out[t * D_MODEL + d];
                h_cur[t * D_MODEL + d] = hout;
                m2[M2_H_CARRY][d + (t << LOG_D_MODEL) + ((l + 1) << (LOG_D_MODEL + LOG_SEQ))] =
                    bb_from_i64(hout);
            }
        }
    }

    // Final handoff `M2_H_IN[b = 24]` + `final_norm` (`slot = 24` in `Norm1024`):
    let mut x_final_last = vec![0i64; D_MODEL];
    for t in 0..FULL_24L_SEQ_LEN {
        for d in 0..D_MODEL {
            m2[M2_H_IN][d + (t << LOG_D_MODEL) + (24 << (LOG_D_MODEL + LOG_SEQ))] =
                bb_from_i64(h_cur[t * D_MODEL + d]);
        }
        let row_idx = t + (24 << LOG_SEQ);
        let yr = fill_rmsnorm_row(
            &mut m3,
            RmsRowTarget {
                cfg: RMS_CFGS[0],
                row_idx,
                w_slot: 24,
                tamper_rho_plus1: false,
            },
            &h_cur[t * D_MODEL..(t + 1) * D_MODEL],
            weights,
            luts,
        );
        if t == FULL_24L_SEQ_LEN - 1 {
            x_final_last = yr;
        }
    }

    // Tied `lm_head` (`248,320` vocab) on `x_final_last` (`out_div = (S_ACT * S_W) / 256 = 512` -> Q8 logits):
    let (logits_vec, rem_logits) = matmul_witness_rows(
        &x_final_last,
        1,
        D_MODEL,
        weights,
        MatmulRowSpec {
            wst_id: WST_EMBED,
            layer_offset_cells: 0,
            out_limit: VOCAB_SIZE,
            in_stride_in_wst: D_MODEL,
            out_div: (S_ACT * S_W) / 256, // 512
        },
    );
    let mut best_tok = 0usize;
    let mut best_logit = i64::MIN;
    let mut logits_i32 = Vec::with_capacity(VOCAB_SIZE);
    for v in 0..VOCAB_SIZE {
        let lv = logits_vec[v];
        logits_i32.push(lv as i32);
        m2[M2_LOGITS][v] = bb_from_i64(lv);
        m2[M2_REM_LOGITS][v] = rem_logits[v];
        if lv > best_logit {
            best_logit = lv;
            best_tok = v;
        }
    }

    let (emitted_token_id, claimed_max_logit) =
        if tamper == Some(Full24LayerTamperKind::FinalLmHeadArgmaxToken) {
            let forged = (best_tok + 1) % VOCAB_SIZE;
            (forged as u32, logits_vec[forged] as i32)
        } else {
            (best_tok as u32, best_logit as i32)
        };

    for v in 0..VOCAB_SIZE {
        let strict = if v < (emitted_token_id as usize) {
            1i64
        } else {
            0i64
        };
        let diff = (claimed_max_logit as i64) - logits_vec[v] - strict;
        // Clamp negative diff to `0` on `FinalLmHeadArgmaxToken` so `D1b` succeeds and verifier catches the argmax lie!
        m2[M2_DIFF_ARGMAX][v] = diff.max(0) as u32;
    }

    Full24LGeneratedWitness {
        m0,
        m1,
        m2,
        m3,
        emitted_token_id,
        claimed_max_logit,
        logits_i32,
    }
}

// ================================================================================================
// §7. Virtual Range `[a, b)` & Virtual Non-Linear LUT Packers (Zero Extra Witness Commitment!)
// ================================================================================================

#[derive(Clone, Copy, Debug)]
struct VirtualRangeSlice {
    mat_id: usize,
    subtable: usize,
    m_vars: usize,
    base_cell: usize,
    add_const_bb: u32,
}

#[derive(Clone, Debug)]
struct RangeBucketPlan {
    m_tab: usize,
    m_wit: usize,
    slices: Vec<VirtualRangeSlice>,
}

fn canonical_range_bucket_plans() -> Vec<RangeBucketPlan> {
    // Group every range check `(mat_id, st, mv, lo, hi)` into power-of-two `m_tab` ceiling:
    // If `hi - lo == 1 << m_tab`, ONLY ONE slice is needed (`0` upper-shift slice)!
    // If `hi - lo < 1 << m_tab`, emit two slices (`-lo` and `-lo + (1<<m_tab) - (hi - lo)`) in that `m_tab`!
    let mut raw_specs: Vec<(usize, usize, usize, i64, i64)> = Vec::with_capacity(180);
    raw_specs.extend_from_slice(&[
        (0, M0_QKV, 22, -30_000, 30_000),
        (0, M0_REM_QKV, 22, 0, 512),
        (0, M0_REM_CONV, 22, 0, 512),
        (0, M0_CONV_SILU, 22, -15_800, 15_800),
        (0, M0_REM_Z, 20, 0, 512),
        (0, M0_GATED, 20, -22_000, 22_000),
        (0, M0_REM_GATED, 20, 0, 256),
        (0, M0_V_BETA, 20, -30_000, 30_000),
        (0, M0_REM_VBETA, 20, 0, 256),
        (0, M0_U_WY, 20, -28_500, 28_500),
        (0, M0_REM_UWY, 20, 0, 512),
        (0, M0_Y_WY, 20, -30_000, 30_000),
        (0, M0_REM_YWY, 20, 0, 1024),
        (0, M0_ATTN_OUT, 19, -30_000, 30_000),
        (0, M0_REM_OUT, 19, 0, 64),
        (0, M0_GAMMA, 17, 0, 1024),
        (0, M0_REM_GAMMA, 17, 0, 4096),
        (0, M0_DKK, 17, -4096, 4096),
        (0, M0_REM_DKK, 17, 0, 512),
        (0, M0_BG, 17, 0, 2048),
        (0, M0_REM_BG, 17, 0, 1024),
        (0, M0_L_WY, 17, -2048, 2048),
        (0, M0_REM_LWY, 17, 0, 512),
        (0, M0_DQK, 17, -4096, 4096),
        (0, M0_REM_DQK, 17, 0, 724),
        (0, M0_A_WY, 17, -2048, 2048),
        (0, M0_REM_AWY, 17, 0, 512),
        (0, M0_REM_B, 13, 0, 512),
        (0, M0_A_PROJ, 13, -30_000, 30_000),
        (0, M0_REM_A, 13, 0, 512),
        (0, M0_REM_GEXP, 13, 0, 512),
        (1, M1_Q_RAW, 18, -15_800, 15_800),
        (1, M1_REM_Q, 18, 0, 512),
        (1, M1_REM_GATE, 18, 0, 512),
        (1, M1_QH_R, 18, -1920, 1920),
        (1, M1_REM_ROPE_Q, 18, 0, 4096),
        (1, M1_AO_H, 18, -30_000, 30_000),
        (1, M1_REM_AOH, 18, 0, 2048),
        (1, M1_AO_G, 18, -22_000, 22_000),
        (1, M1_REM_AOG, 18, 0, 1024),
        (1, M1_ATTN_OUT, 17, -30_000, 30_000),
        (1, M1_REM_OUT, 17, 0, 64),
        (1, M1_K_RAW, 16, -15_800, 15_800),
        (1, M1_REM_K, 16, 0, 512),
        (1, M1_V_PROJ, 16, -28_000, 28_000),
        (1, M1_REM_V, 16, 0, 512),
        (1, M1_KH_R, 16, -1920, 1920),
        (1, M1_REM_ROPE_K, 16, 0, 4096),
        (1, M1_SC_Q8, 14, -16_384, 16_384),
        (1, M1_REM_SC, 14, 0, 64),
        (1, M1_P_SM, 14, 0, 2049),
        (1, M1_REM_PSM, 14, 0, 65_536),
        (1, M1_DIFF_PSM, 14, 0, 65_536),
        (1, M1_M_MAX, 10, -16_384, 16_384),
        (1, M1_Z_SM_M1, 10, 0, 65_536),
        (2, M2_REM_GATE, 21, 0, 512),
        (2, M2_MLP_UP, 21, -30_000, 30_000),
        (2, M2_REM_UP, 21, 0, 512),
        (2, M2_SWIGLU, 21, -22_000, 22_000),
        (2, M2_REM_SWIGLU, 21, 0, 512),
        (2, M2_H_CARRY, 19, -30_000, 30_000),
        (2, M2_H_IN, 19, -30_000, 30_000),
        (2, M2_H_MID, 19, -30_000, 30_000),
        (2, M2_MLP_OUT, 19, -30_000, 30_000),
        (2, M2_REM_MLPOUT, 19, 0, 32),
        (2, M2_LOGITS, 18, -30_000, 30_000),
        (2, M2_REM_LOGITS, 18, 0, 512),
        (2, M2_DIFF_ARGMAX, 18, 0, 65_536),
    ]);

    for cfg in RMS_CFGS {
        let b = cfg.grp * RGRP_STRIDE;
        let mf = cfg.log_d + cfg.m_row;
        let mb = mf - 4;
        let mr = cfg.m_row;
        let div_ms = (1usize << cfg.log_d) / 32;
        let y_bound = if cfg.grp == 0 { 22_000 } else { 30_000 };
        let ms_hi_bound = if cfg.grp == 0 { 3_800 } else { 7_650 };
        raw_specs.extend_from_slice(&[
            (3, b + RGRP_SQLO, mf, 0, 8192),
            (3, b + RGRP_SQHI, mf, 0, 7650),
            (3, b + RGRP_RSQ, mf, 0, 16),
            (3, b + RGRP_UQ9, mf, -16_384, 16_384),
            (3, b + RGRP_RU, mf, 0, 2048),
            (3, b + RGRP_YOUT, mf, -y_bound, y_bound),
            (3, b + RGRP_RY, mf, 0, cfg.gain_div),
            (3, b + RGRP_B128_LO, mb, 0, 8192),
            (3, b + RGRP_B128_HI, mb, 0, 1910),
            (3, b + RGRP_RB128, mb, 0, 32),
            (3, b + RGRP_MS_LO, mr, 0, 8192),
            (3, b + RGRP_MS_HI, mr, 0, ms_hi_bound),
            (3, b + RGRP_RMS, mr, 0, div_ms as i64),
            (3, b + RGRP_RNORM, mr, 0, 16_384),
            (3, b + RGRP_DIFF_NORM, mr, 0, 16_384),
            (3, b + RGRP_RHO_LO, mr, 0, 4096),
            (3, b + RGRP_RHO_HI, mr, 0, 64),
            (3, b + RGRP_RRHO, mr, 0, 128),
            (3, b + RGRP_DIFF_RHO, mr, 0, 128),
        ]);
    }

    // Group into 3 clean `m_tab` tiers: `9` (`512`), `13` (`8192`), `16` (`65536`), splitting any bucket `> 2^{24}`!
    let mut by_tab: BTreeMap<usize, Vec<(usize, usize, usize, u32)>> = BTreeMap::new();
    for (mat_id, st, mv, lo, hi) in raw_specs {
        let width = hi - lo;
        let m_tab = if width <= 512 {
            9usize
        } else if width <= 8192 {
            13usize
        } else {
            16usize
        };
        let tab_cap = 1i64 << m_tab;
        let entry = by_tab.entry(m_tab).or_default();
        entry.push((mat_id, st, mv, bb_from_i64(-lo)));
        if width < tab_cap {
            entry.push((mat_id, st, mv, bb_from_i64(-lo + (tab_cap - width))));
        }
    }

    let max_bucket_cells = 1usize << 24; // `D1bRangeExt4Proof::read_from` caps `m_wit <= 24`!
    let mut plans = Vec::new();
    for (m_tab, mut items) in by_tab {
        items.sort_by_key(|item| std::cmp::Reverse(item.2));
        let mut cur_slices = Vec::new();
        let mut cur_off = 0usize;
        for (mat_id, st, mv, add_c) in items {
            let sz = 1usize << mv;
            if cur_off + sz > max_bucket_cells && !cur_slices.is_empty() {
                let m_wit = cur_off
                    .max(1usize << m_tab)
                    .next_power_of_two()
                    .trailing_zeros() as usize;
                plans.push(RangeBucketPlan {
                    m_tab,
                    m_wit,
                    slices: cur_slices,
                });
                cur_slices = Vec::new();
                cur_off = 0;
            }
            debug_assert_eq!(cur_off & (sz - 1), 0);
            cur_slices.push(VirtualRangeSlice {
                mat_id,
                subtable: st,
                m_vars: mv,
                base_cell: cur_off,
                add_const_bb: add_c,
            });
            cur_off += sz;
        }
        if !cur_slices.is_empty() {
            let m_wit = cur_off
                .max(1usize << m_tab)
                .next_power_of_two()
                .trailing_zeros() as usize;
            plans.push(RangeBucketPlan {
                m_tab,
                m_wit,
                slices: cur_slices,
            });
        }
    }
    plans
}

// ================================================================================================
// §8. Complete `Full24LayerQwen35Receipt` (`Ext10` + `Digest400`), Prover, & Standalone Verifier
// ================================================================================================

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct SecSecEinSumOpening {
    pub prf: BlindedEinSumExt10Proof,
    pub left_at_r: Ext10,
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct SecPubWeightEinSumOpening {
    pub prf: BlindedEinSumExt10Proof,
    pub weight_at_r: Ext10,
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Full24LayerQwen35Receipt {
    pub model_root: WeightModelRoot24L,
    pub prompt_tokens: [u32; FULL_24L_SEQ_LEN],
    pub emitted_next_token_id: u32,
    pub claimed_max_logit: i32,
    pub online_tree_nonce: [u8; 32],
    pub online_joint_root: Digest400,
    pub range_d1b_proofs: Vec<D1bRangeExt10Proof>,
    pub lut_d1b_proofs: [D1bRangeExt10Proof; 5],
    pub weight_matmul_proofs: Vec<SecPubWeightEinSumOpening>,
    pub pub_ind_proofs: Vec<BlindedEinSumExt10Proof>,
    pub sec_sec_proofs: Vec<SecSecEinSumOpening>,
    pub d1b_eval_count: u16,
    pub init_eval_count: u16,
    pub linear_point_evals: Vec<Ext10>,
    pub weight_whir_proof: PublicWeightOpeningProof24L,
    pub online_whir_proof: WhirBatchOpeningProofExt10,
}

impl Full24LayerQwen35Receipt {
    pub fn to_bytes(&self) -> Vec<u8> {
        let mut out = Vec::with_capacity(2_200_000);
        out.extend_from_slice(FULL_24L_MAGIC);
        self.model_root.write_to(&mut out);
        for &t in &self.prompt_tokens {
            out.extend_from_slice(&t.to_le_bytes());
        }
        out.extend_from_slice(&self.emitted_next_token_id.to_le_bytes());
        out.extend_from_slice(&self.claimed_max_logit.to_le_bytes());
        out.extend_from_slice(&self.online_tree_nonce);
        out.extend_from_slice(&self.online_joint_root);
        out.push(self.range_d1b_proofs.len() as u8);
        for p in &self.range_d1b_proofs {
            p.write_to(&mut out);
        }
        for p in &self.lut_d1b_proofs {
            p.write_to(&mut out);
        }
        out.push(self.weight_matmul_proofs.len() as u8);
        for wp in &self.weight_matmul_proofs {
            wp.prf.write_to(&mut out);
            out.extend_from_slice(&wp.weight_at_r.to_bytes());
        }
        out.push(self.pub_ind_proofs.len() as u8);
        for ip in &self.pub_ind_proofs {
            ip.write_to(&mut out);
        }
        out.push(self.sec_sec_proofs.len() as u8);
        for sp in &self.sec_sec_proofs {
            sp.prf.write_to(&mut out);
            out.extend_from_slice(&sp.left_at_r.to_bytes());
        }
        out.extend_from_slice(&self.d1b_eval_count.to_le_bytes());
        out.extend_from_slice(&self.init_eval_count.to_le_bytes());
        pack_ext10_slice(&self.linear_point_evals, &mut out);
        self.weight_whir_proof.write_to(&mut out);
        self.online_whir_proof.write_to(&mut out);
        out
    }

    pub fn from_bytes(bytes: &[u8]) -> Result<Self, String> {
        let mut cur = ByteCursor::new(bytes);
        let magic = cur.read_exact(8)?;
        if magic != FULL_24L_MAGIC {
            return Err("invalid Full24LayerQwen35Receipt magic".into());
        }
        let model_root = WeightModelRoot24L::read_from(&mut cur)?;
        let mut prompt_tokens = [0u32; FULL_24L_SEQ_LEN];
        for slot in &mut prompt_tokens {
            *slot = cur.read_u32()?;
        }
        let emitted_next_token_id = cur.read_u32()?;
        let claimed_max_logit = i32::from_le_bytes(cur.read_exact(4)?.try_into().unwrap());
        let online_tree_nonce = cur.read_arr32()?;
        let online_joint_root = read_digest50(&mut cur)?;
        let n_rng = cur.read_u8()? as usize;
        if n_rng == 0 || n_rng > 16 {
            return Err("invalid range_d1b_proofs count".into());
        }
        let mut range_d1b_proofs = Vec::with_capacity(n_rng);
        for _ in 0..n_rng {
            range_d1b_proofs.push(D1bRangeExt10Proof::read_from(&mut cur)?);
        }
        let lut_d1b_proofs = [
            D1bRangeExt10Proof::read_from(&mut cur)?,
            D1bRangeExt10Proof::read_from(&mut cur)?,
            D1bRangeExt10Proof::read_from(&mut cur)?,
            D1bRangeExt10Proof::read_from(&mut cur)?,
            D1bRangeExt10Proof::read_from(&mut cur)?,
        ];
        let n_wm = cur.read_u8()? as usize;
        if n_wm > 32 {
            return Err("invalid weight_matmul_proofs count".into());
        }
        let mut weight_matmul_proofs = Vec::with_capacity(n_wm);
        for _ in 0..n_wm {
            let prf = BlindedEinSumExt10Proof::read_from(&mut cur)?;
            let weight_at_r = read_ext10_raw(&mut cur)?;
            weight_matmul_proofs.push(SecPubWeightEinSumOpening { prf, weight_at_r });
        }
        let n_pi = cur.read_u8()? as usize;
        if n_pi > 32 {
            return Err("invalid pub_ind_proofs count".into());
        }
        let mut pub_ind_proofs = Vec::with_capacity(n_pi);
        for _ in 0..n_pi {
            pub_ind_proofs.push(BlindedEinSumExt10Proof::read_from(&mut cur)?);
        }
        let n_ss = cur.read_u8()? as usize;
        if n_ss > 64 {
            return Err("invalid sec_sec_proofs count".into());
        }
        let mut sec_sec_proofs = Vec::with_capacity(n_ss);
        for _ in 0..n_ss {
            let prf = BlindedEinSumExt10Proof::read_from(&mut cur)?;
            let left_at_r = read_ext10_raw(&mut cur)?;
            sec_sec_proofs.push(SecSecEinSumOpening { prf, left_at_r });
        }
        let d1b_eval_count = u16::from_le_bytes(cur.read_exact(2)?.try_into().unwrap());
        let init_eval_count = u16::from_le_bytes(cur.read_exact(2)?.try_into().unwrap());
        let linear_point_evals = unpack_ext10_slice(&mut cur, 512)?;
        if (d1b_eval_count as usize) + (init_eval_count as usize) > linear_point_evals.len() {
            return Err("linear_point_evals segment counts exceed slice len".into());
        }
        let weight_whir_proof = PublicWeightOpeningProof24L::read_from(&mut cur)?;
        let online_whir_proof = WhirBatchOpeningProofExt10::read_from(&mut cur)?;
        if cur.remaining() != 0 {
            return Err(format!(
                "trailing {} bytes in Full24LayerQwen35Receipt",
                cur.remaining()
            ));
        }
        let parsed = Self {
            model_root,
            prompt_tokens,
            emitted_next_token_id,
            claimed_max_logit,
            online_tree_nonce,
            online_joint_root,
            range_d1b_proofs,
            lut_d1b_proofs,
            weight_matmul_proofs,
            pub_ind_proofs,
            sec_sec_proofs,
            d1b_eval_count,
            init_eval_count,
            linear_point_evals,
            weight_whir_proof,
            online_whir_proof,
        };
        if parsed.to_bytes().as_slice() != bytes {
            return Err("non-canonical Full24LayerQwen35Receipt byte representation".into());
        }
        Ok(parsed)
    }
}

fn all_gmask_specs_24l() -> Vec<GMaskSpecExt10> {
    vec![
        GMaskSpecExt10::new("wm_gdn_qkv", 5 + 10, 3),
        GMaskSpecExt10::new("wm_gdn_z", 5 + 10, 3),
        GMaskSpecExt10::new("wm_gdn_b", 5 + 10, 3),
        GMaskSpecExt10::new("wm_gdn_a", 5 + 10, 3),
        GMaskSpecExt10::new("wm_gdn_out", 5 + 11, 3),
        GMaskSpecExt10::new("wm_gdn_conv", 18 + 2, 3),
        GMaskSpecExt10::new("wm_gdn_sp_alog", 9, 3),
        GMaskSpecExt10::new("wm_gqa_q", 3 + 10, 3),
        GMaskSpecExt10::new("wm_gqa_gate", 3 + 10, 3),
        GMaskSpecExt10::new("wm_gqa_k", 3 + 10, 3),
        GMaskSpecExt10::new("wm_gqa_v", 3 + 10, 3),
        GMaskSpecExt10::new("wm_gqa_o", 3 + 11, 3),
        GMaskSpecExt10::new("wm_mlp_gate", 5 + 10, 3),
        GMaskSpecExt10::new("wm_mlp_up", 5 + 10, 3),
        GMaskSpecExt10::new("wm_mlp_down", 5 + 12, 3),
        GMaskSpecExt10::new("wm_lm_head", 1 + 9, 3),
        GMaskSpecExt10::new("wm_rms0_gain", 20, 3),
        GMaskSpecExt10::new("wm_rms1_gain", 21, 3),
        GMaskSpecExt10::new("wm_rms2_gain", 19, 3),
        GMaskSpecExt10::new("pi_gdn_gamma_zc", 17, 3),
        GMaskSpecExt10::new("pi_gdn_lwy_slt", 17, 3),
        GMaskSpecExt10::new("pi_gdn_awy_ut", 17, 3),
        GMaskSpecExt10::new("pi_gqa_rope_q_diag", 18, 3),
        GMaskSpecExt10::new("pi_gqa_rope_q_cross", 18, 3),
        GMaskSpecExt10::new("pi_gqa_rope_k_diag", 16, 3),
        GMaskSpecExt10::new("pi_gqa_rope_k_cross", 16, 3),
        GMaskSpecExt10::new("pi_gqa_sc_caus", 14, 3),
        GMaskSpecExt10::new("pi_gqa_sel_caus", 14, 3),
        GMaskSpecExt10::new("pi_gqa_usm_caus", 14, 3),
        GMaskSpecExt10::new("pi_gqa_esm_caus", 14, 3),
        GMaskSpecExt10::new("pi_gqa_psm_caus", 14, 3),
        GMaskSpecExt10::new("pi_gqa_dpsm_caus", 14, 3),
        GMaskSpecExt10::new("pi_rms0_dnorm", 10, 3),
        GMaskSpecExt10::new("pi_rms1_dnorm", 14, 3),
        GMaskSpecExt10::new("pi_rms2_dnorm", 11, 3),
        GMaskSpecExt10::new("ss_gdn_gamma_rec", 17, 3),
        GMaskSpecExt10::new("ss_gdn_dkk", 9 + 7, 3),
        GMaskSpecExt10::new("ss_gdn_bg", 17, 3),
        GMaskSpecExt10::new("ss_gdn_lwy", 17, 3),
        GMaskSpecExt10::new("ss_gdn_dqk", 9 + 7, 3),
        GMaskSpecExt10::new("ss_gdn_awy", 17, 3),
        GMaskSpecExt10::new("ss_gdn_vbeta", 20, 3),
        GMaskSpecExt10::new("ss_gdn_uwy_solve", 9 + 4, 3),
        GMaskSpecExt10::new("ss_gdn_ywy_read", 9 + 4, 3),
        GMaskSpecExt10::new("ss_gdn_gated", 20, 3),
        GMaskSpecExt10::new("ss_gqa_qk", 10 + 8, 3),
        GMaskSpecExt10::new("ss_gqa_sel_bool", 14, 3),
        GMaskSpecExt10::new("ss_gqa_sel_max", 14, 3),
        GMaskSpecExt10::new("ss_gqa_psm_div", 14, 3),
        GMaskSpecExt10::new("ss_gqa_pv", 6 + 4, 3),
        GMaskSpecExt10::new("ss_gqa_aog", 18, 3),
        GMaskSpecExt10::new("ss_mlp_swiglu", 21, 3),
        GMaskSpecExt10::new("ss_rms0_sq", 20, 3),
        GMaskSpecExt10::new("ss_rms0_p4u", 10, 3),
        GMaskSpecExt10::new("ss_rms0_p2r", 10, 3),
        GMaskSpecExt10::new("ss_rms0_xrho", 20, 3),
        GMaskSpecExt10::new("ss_rms1_sq", 21, 3),
        GMaskSpecExt10::new("ss_rms1_p4u", 14, 3),
        GMaskSpecExt10::new("ss_rms1_p2r", 14, 3),
        GMaskSpecExt10::new("ss_rms1_xrho", 21, 3),
        GMaskSpecExt10::new("ss_rms2_sq", 19, 3),
        GMaskSpecExt10::new("ss_rms2_p4u", 11, 3),
        GMaskSpecExt10::new("ss_rms2_p2r", 11, 3),
        GMaskSpecExt10::new("ss_rms2_xrho", 19, 3),
    ]
}

fn concat_pts(parts: &[&[Ext10]]) -> Vec<Ext10> {
    let len: usize = parts.iter().map(|p| p.len()).sum();
    let mut out = Vec::with_capacity(len);
    for p in parts {
        out.extend_from_slice(p);
    }
    out
}

fn bits_to_ext10(val: usize, num_bits: usize) -> Vec<Ext10> {
    (0..num_bits)
        .map(|b| {
            if ((val >> b) & 1) == 1 {
                Ext10::ONE
            } else {
                Ext10::ZERO
            }
        })
        .collect()
}

fn fold_mid_u32_for_einsum(
    tab: &[u32],
    log_lo: usize,
    log_mid: usize,
    log_hi: usize,
    z_mid: &[Ext10],
) -> Vec<Ext10> {
    let lo_len = 1usize << log_lo;
    let mid_len = 1usize << log_mid;
    let hi_len = 1usize << log_hi;
    assert_eq!(tab.len(), lo_len * mid_len * hi_len);
    let eq_mid = build_eq_table_lsb_ext10(z_mid);
    let p_u128 = P as u128;
    let rows: Vec<Vec<Ext10>> = (0..hi_len)
        .into_par_iter()
        .map(|hi| {
            let mut acc_lo = vec![[0u128; 10]; lo_len];
            let hi_base = hi << (log_lo + log_mid);
            for m in 0..mid_len {
                let ew = eq_mid[m].0;
                let sl = &tab[hi_base + (m << log_lo)..hi_base + ((m + 1) << log_lo)];
                for lo in 0..lo_len {
                    let v = sl[lo] as u128;
                    if v != 0 {
                        for l in 0..10 {
                            acc_lo[lo][l] += v * (ew[l] as u128);
                        }
                    }
                }
            }
            acc_lo
                .into_iter()
                .map(|a| Ext10(std::array::from_fn(|l| (a[l] % p_u128) as u32)))
                .collect()
        })
        .collect();
    let mut out = vec![Ext10::ZERO; hi_len * lo_len];
    for (hi, vec_lo) in rows.into_iter().enumerate() {
        for (lo, val) in vec_lo.into_iter().enumerate() {
            out[hi + (lo << log_hi)] = val;
        }
    }
    out
}

fn online_shapes_24l(num_range_buckets: usize) -> [WhirExt10MatrixShape; 4] {
    let m0_vars = [
        22, 22, 22, 22, 22, 20, 20, 20, 20, 20, 20, 20, 20, 20, 20, 20, 19, 19, 17, 17, 17, 17, 17,
        17, 17, 17, 17, 17, 17, 17, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13,
    ];
    let m1_vars = [
        18, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18, 17, 17, 16, 16, 16, 16, 16, 16, 14, 14, 14, 14,
        14, 14, 14, 14, 14, 10, 10, 10,
    ];
    let plans = canonical_range_bucket_plans();
    assert_eq!(plans.len(), num_range_buckets);
    let mut m2_vars = vec![
        21, 21, 21, 21, 21, 21, 21, 19, 19, 19, 19, 19, 18, 18, 18, 17, 15, 15, 15, 15, 12, 12, 12,
        12, 12, 12, 12, 12, 12, 12,
    ];
    for pl in &plans {
        m2_vars.push(pl.m_tab);
    }
    let mut m3_vars = Vec::with_capacity(M3_COUNT);
    for cfg in RMS_CFGS {
        let mf = cfg.log_d + cfg.m_row;
        let mb = mf - 4;
        let mr = cfg.m_row;
        m3_vars.extend_from_slice(&[
            mf, mf, mf, mf, mf, mf, mf, mb, mb, mb, mr, mr, mr, mr, mr, mr, mr, mr, mr, mr, mr, mr,
            mr, mr,
        ]);
    }
    [
        WhirExt10MatrixShape::new_zk_mc19(&m0_vars),
        WhirExt10MatrixShape::new_zk_mc19(&m1_vars),
        WhirExt10MatrixShape::new_zk_mc19(&m2_vars),
        WhirExt10MatrixShape::new_zk_mc19(&m3_vars),
    ]
}

const M2D_MULT_RSQRT: usize = 15; // 17
const M2D_MULT_SILU: usize = 16; // 15
const M2D_MULT_SIG: usize = 17; // 15
const M2D_MULT_SP: usize = 18; // 15
const M2D_MULT_EXPNEG: usize = 19; // 15
const M2D_GM_LIMBS: [usize; 10] = [20, 21, 22, 23, 24, 25, 26, 27, 28, 29];
const M2D_RANGE_MULT_BASE: usize = 30;

/// Canonical interactive Fiat-Shamir round count of `Full24LayerQwen35Receipt` (`480 < 512`):
/// - `1` (`tup_beta`s + `alpha`s) + `1` (`etas_s0`) + `325` (`step = 0..=24` lockstep `D1b` GKR) = `327`,
/// - `1` (`z_*` parallel squeeze) + `22` (`rho`s + `21` lockstep `BlindedEinSum` rounds) = `23`,
/// - `58` (`PublicWeight` WHIR: `1` `beta` + `9` `row_sc` + `22` `col_sc` + `1` `gammas` + `1` `th_ev`
///   + `[5 + 6 + 6 + 6]` 4-stage progressive cascade + `1` final shift queries),
/// - `72` (`Online` WHIR: `1` `betas + rhos` + `26` `mc=19, mr_max=7` lockstep `row_sc`
///   + `1` `bgms + lams` + `20` `shared_csc` + `1` `gammas` + `1` `mus + ths`
///   + `[6 + 5 + 5 + 5]` 4-stage progressive cascade + `1` final shift queries).
///
/// Total = `327 + 23 + 58 + 72` = **`480 < 512`**!
pub const FULL_24L_EXPECTED_INTERACTIVE_ROUNDS: usize = 480;

pub fn prove_full_24l_qwen35_turn_from_prompt(
    weights: &PrecomputedModelWeights24L,
    tokenizer: &QwenBpeTokenizer,
    prompt_text: &str,
) -> Result<Full24LayerQwen35Receipt, String> {
    let ids = tokenizer.encode(prompt_text);
    if ids.len() != FULL_24L_SEQ_LEN {
        return Err(format!(
            "expected {FULL_24L_SEQ_LEN} BPE tokens, prompt encoded to {} tokens",
            ids.len()
        ));
    }
    let mut arr = [0u32; FULL_24L_SEQ_LEN];
    arr.copy_from_slice(&ids);
    prove_full_24l_qwen35_turn(weights, &arr)
}

pub fn prove_full_24l_qwen35_turn(
    weights: &PrecomputedModelWeights24L,
    prompt_tokens: &[u32; FULL_24L_SEQ_LEN],
) -> Result<Full24LayerQwen35Receipt, String> {
    prove_full_24l_qwen35_turn_inner(weights, prompt_tokens, None)
}

pub fn prove_tampered_full_24l_qwen35_turn(
    weights: &PrecomputedModelWeights24L,
    prompt_tokens: &[u32; FULL_24L_SEQ_LEN],
    tamper: Full24LayerTamperKind,
) -> Result<Full24LayerQwen35Receipt, String> {
    prove_full_24l_qwen35_turn_inner(weights, prompt_tokens, Some(tamper))
}

type WitPtMapFn = fn(&[Ext10]) -> Vec<Ext10>;

struct TermProveCtx {
    term_evs: Vec<Ext10>,
    online_claims: [Vec<JointLinearClaimExt10>; 4],
    weight_claims: Vec<PublicWeightClaim24L>,
    weight_matmul_proofs: Vec<SecPubWeightEinSumOpening>,
    pub_ind_proofs: Vec<BlindedEinSumExt10Proof>,
    sec_sec_proofs: Vec<SecSecEinSumOpening>,
}

impl TermProveCtx {
    fn push_term_eval(
        &mut self,
        mats_all: &[&Vec<Vec<u32>>; 4],
        mat_id: usize,
        st: usize,
        pt: Vec<Ext10>,
    ) -> Ext10 {
        let v = mle_eval_bb_at_ext10(&mats_all[mat_id][st], &pt);
        self.term_evs.push(v);
        self.online_claims[mat_id].push(JointLinearClaimExt10::point_eval(st, pt, v));
        v
    }
}

fn absorb_terminal_einsum_batch(
    tr: &mut Ext10Transcript,
    term_evs: &[Ext10],
    wm_proofs: &[SecPubWeightEinSumOpening],
    ss_proofs: &[SecSecEinSumOpening],
) {
    let mut buf = Vec::with_capacity(term_evs.len() + wm_proofs.len() + ss_proofs.len());
    buf.extend_from_slice(term_evs);
    for wp in wm_proofs {
        buf.push(wp.weight_at_r);
    }
    for sp in ss_proofs {
        buf.push(sp.left_at_r);
    }
    tr.absorb_ext10_slice(b"term_es_batch", &buf);
}

fn prove_full_24l_qwen35_turn_inner(
    weights: &PrecomputedModelWeights24L,
    prompt_tokens: &[u32; FULL_24L_SEQ_LEN],
    tamper: Option<Full24LayerTamperKind>,
) -> Result<Full24LayerQwen35Receipt, String> {
    let _ = (
        M0_COUNT,
        M1_COUNT,
        M2_COUNT,
        M2_MULT_RSQRT,
        M2_MULT_RANGE0,
        M2_MULT_RANGE1,
        M2_MULT_RANGE2,
        M2_MULT_SILU,
        M2_MULT_SIG,
        M2_MULT_SP,
        M2_MULT_EXPNEG,
        M2_GM_LIMB0,
        M2_GM_LIMB1,
        M2_GM_LIMB2,
        M2_GM_LIMB3,
    );
    for &tid in prompt_tokens {
        if (tid as usize) >= QWEN_DEFINED_TOKENS {
            return Err(format!("token id {tid} >= {QWEN_DEFINED_TOKENS}"));
        }
    }

    let luts = public_luts_24l();
    let wit = generate_24l_witness(weights, prompt_tokens, tamper);
    let m0 = wit.m0;
    let m1 = wit.m1;
    let m3 = wit.m3;

    let range_plans = canonical_range_bucket_plans();
    let shapes = online_shapes_24l(range_plans.len());

    let gm_specs = all_gmask_specs_24l();
    let mut gm_rng = CShakeRng::from_seed(b"QW35-24L-GMASK10-RNG-V2", &os_random_seed_32());
    let gmask = GMaskExt10::sample(gm_specs.clone(), &mut gm_rng);
    let gm_limbs = gmask.to_ten_bb_tables();
    assert_eq!(gm_limbs[0].len(), 4096, "expected GMaskExt10 limb len 4096");

    let mut m2 = Vec::with_capacity(M2D_RANGE_MULT_BASE + range_plans.len());
    for i in 0..15 {
        m2.push(wit.m2[i].clone());
    }
    m2.push(vec![0u32; 1 << 17]); // 15: Rsqrt
    m2.push(vec![0u32; 1 << 15]); // 16: SiLU
    m2.push(vec![0u32; 1 << 15]); // 17: Sigmoid
    m2.push(vec![0u32; 1 << 15]); // 18: Softplus
    m2.push(vec![0u32; 1 << 15]); // 19: ExpNeg
    for limb in &gm_limbs {
        m2.push(limb.clone()); // 20..30
    }

    let mats_ref = [&m0, &m1, &m2, &m3];
    let range_bufs_and_mults: Vec<(Vec<u32>, Vec<u32>)> = range_plans
        .par_iter()
        .map(|pl| {
            let mut buf = vec![0u32; 1usize << pl.m_wit];
            for sl in &pl.slices {
                let src = &mats_ref[sl.mat_id][sl.subtable];
                let dst = &mut buf[sl.base_cell..sl.base_cell + src.len()];
                for (d, &v) in dst.iter_mut().zip(src.iter()) {
                    *d = badd(v, sl.add_const_bb);
                }
            }
            let mult = compute_d1b_multiplicities(&buf, pl.m_tab)
                .expect("honest/clamped virtual range slice in [0, 2^m_tab)");
            (buf, mult)
        })
        .collect();
    for (_, mult) in &range_bufs_and_mults {
        m2.push(mult.clone());
    }

    // Virtual LUT buffers:
    let mut silu_wx = vec![0u32; 1 << 23];
    let mut silu_wy = vec![0u32; 1 << 23];
    silu_wx[0..(1 << 22)].copy_from_slice(&m0[M0_CONV_PRE]);
    silu_wy[0..(1 << 22)].copy_from_slice(&m0[M0_CONV_SILU]);
    silu_wx[(1 << 22)..(1 << 22) + (1 << 21)].copy_from_slice(&m2[M2_MLP_GATE]);
    silu_wy[(1 << 22)..(1 << 22) + (1 << 21)].copy_from_slice(&m2[M2_GATE_SILU]);
    silu_wx[(1 << 22) + (1 << 21)..(1 << 22) + (1 << 21) + (1 << 20)]
        .copy_from_slice(&m0[M0_Z_PROJ]);
    silu_wy[(1 << 22) + (1 << 21)..(1 << 22) + (1 << 21) + (1 << 20)]
        .copy_from_slice(&m0[M0_Z_SILU]);
    let mut mult_silu = vec![0u32; 1 << 15];
    for &xb in &silu_wx {
        mult_silu[(bb_to_signed_i64(xb) + 16_384) as usize] += 1;
    }
    m2[M2D_MULT_SILU] = mult_silu;

    let mut sig_wx = vec![0u32; 1 << 19];
    let mut sig_wy = vec![512u32; 1 << 19];
    sig_wx[0..(1 << 18)].copy_from_slice(&m1[M1_GATE]);
    sig_wy[0..(1 << 18)].copy_from_slice(&m1[M1_SIG_GATE]);
    sig_wx[(1 << 18)..(1 << 18) + (1 << 13)].copy_from_slice(&m0[M0_B_PROJ]);
    sig_wy[(1 << 18)..(1 << 18) + (1 << 13)].copy_from_slice(&m0[M0_BETA_Q10]);
    let mut mult_sig = vec![0u32; 1 << 15];
    for &xb in &sig_wx {
        mult_sig[(bb_to_signed_i64(xb) + 16_384) as usize] += 1;
    }
    m2[M2D_MULT_SIG] = mult_sig;

    let mut sp_wx = vec![0u32; 1 << 15];
    let mut sp_wy = vec![luts.sp_y_bb[16_384]; 1 << 15];
    sp_wx[0..(1 << 13)].copy_from_slice(&m0[M0_SP_IN]);
    sp_wy[0..(1 << 13)].copy_from_slice(&m0[M0_SP_Q8]);
    let mut mult_sp = vec![0u32; 1 << 15];
    for &xb in &sp_wx {
        mult_sp[(bb_to_signed_i64(xb) + 16_384) as usize] += 1;
    }
    m2[M2D_MULT_SP] = mult_sp;

    let mut en_wu = vec![0u32; 1 << 15];
    let mut en_wy = vec![4096u32; 1 << 15];
    en_wu[0..(1 << 14)].copy_from_slice(&m1[M1_U_SM]);
    en_wy[0..(1 << 14)].copy_from_slice(&m1[M1_E_SM_RAW]);
    en_wu[(1 << 14)..(1 << 14) + (1 << 13)].copy_from_slice(&m0[M0_G_EXP]);
    en_wy[(1 << 14)..(1 << 14) + (1 << 13)].copy_from_slice(&m0[M0_ALPHA_Q12]);
    let mut mult_en = vec![0u32; 1 << 15];
    for &ub in &en_wu {
        mult_en[ub as usize] += 1;
    }
    m2[M2D_MULT_EXPNEG] = mult_en;

    let mut rsq_wcols: [Vec<u32>; 5] =
        std::array::from_fn(|c| vec![if c == 1 { 1u32 } else { 0u32 }; 1 << 17]);
    let rsq_srcs = [
        (1usize, 0usize, 1usize << 14),
        (2usize, 1usize << 14, 1usize << 11),
        (0usize, (1usize << 14) + (1usize << 11), 1usize << 10),
    ];
    let col_offs = [RGRP_POW4, RGRP_POW2, RGRP_HPOW2, RGRP_UMS, RGRP_RMLUT];
    for &(grp, dst_off, len) in &rsq_srcs {
        for (c, &co) in col_offs.iter().enumerate() {
            rsq_wcols[c][dst_off..dst_off + len]
                .copy_from_slice(&m3[grp * RGRP_STRIDE + co][..len]);
        }
    }
    let mut mult_rsq = vec![0u32; 1 << 17];
    for (&p4, &u_val) in rsq_wcols[0].iter().zip(rsq_wcols[3].iter()) {
        let slot = if p4 == 0 {
            0usize
        } else {
            let e = (p4.trailing_zeros() / 2) as u8;
            luts.rsqrt_slot_map[&(e, u_val as u16)]
        };
        mult_rsq[slot] += 1;
    }
    m2[M2D_MULT_RSQRT] = mult_rsq;

    // Joint Stage-0 commitment across all 4 online ZK super-matrices:
    let m0_slices: Vec<&[u32]> = m0.iter().map(|v| v.as_slice()).collect();
    let m1_slices: Vec<&[u32]> = m1.iter().map(|v| v.as_slice()).collect();
    let m2_slices: Vec<&[u32]> = m2.iter().map(|v| v.as_slice()).collect();
    let m3_slices: Vec<&[u32]> = m3.iter().map(|v| v.as_slice()).collect();
    let online_batch = JointOnlineCommittedBatchExt10::commit(
        shapes.clone(),
        [&m0_slices, &m1_slices, &m2_slices, &m3_slices],
    );
    let online_tree_nonce = online_batch.tree_nonce;
    let online_joint_root = online_batch.root;

    // Transcript initialization:
    let mut tr = Ext10Transcript::new(b"QW35-FULL24L-AUDIT-EXT10-V2");
    weights.model_root.absorb_into(&mut tr);
    for (i, &t) in prompt_tokens.iter().enumerate() {
        tr.absorb_u32(b"tok_in", (i as u32) ^ (t << 5));
        tr.absorb_u32(b"tok_id", t);
    }
    tr.absorb_u32(b"tok_out", wit.emitted_token_id);
    tr.absorb_u32(b"max_logit", wit.claimed_max_logit as u32);
    tr.absorb_nonce32(b"onl_nonce", &online_tree_nonce);
    tr.absorb_digest50(b"onl_root", &online_joint_root);

    // Step A & B: Lockstep 13-Tree `D1b` LogUp-GKR (`8` range buckets + `5` non-linear public LUTs):
    let mut d1b_tasks: Vec<D1bProverTask<'_>> = Vec::with_capacity(range_plans.len() + 5);
    for (pl, (buf, mult)) in range_plans.iter().zip(range_bufs_and_mults.iter()) {
        d1b_tasks.push(D1bProverTask::Range {
            rem_table: buf,
            mult_table: mult,
            m_wit: pl.m_wit,
            m_tab: pl.m_tab,
        });
    }
    d1b_tasks.push(D1bProverTask::TuplePublic {
        wit_cols: vec![&silu_wx, &silu_wy],
        pub_cols: vec![&luts.silu_x_bb, &luts.silu_y_bb],
        mult_table: &m2[M2D_MULT_SILU],
    });
    d1b_tasks.push(D1bProverTask::TuplePublic {
        wit_cols: vec![&sig_wx, &sig_wy],
        pub_cols: vec![&luts.sig_x_bb, &luts.sig_y_bb],
        mult_table: &m2[M2D_MULT_SIG],
    });
    d1b_tasks.push(D1bProverTask::TuplePublic {
        wit_cols: vec![&sp_wx, &sp_wy],
        pub_cols: vec![&luts.sp_x_bb, &luts.sp_y_bb],
        mult_table: &m2[M2D_MULT_SP],
    });
    d1b_tasks.push(D1bProverTask::TuplePublic {
        wit_cols: vec![&en_wu, &en_wy],
        pub_cols: vec![&luts.expneg_u_bb, &luts.expneg_y_bb],
        mult_table: &m2[M2D_MULT_EXPNEG],
    });
    d1b_tasks.push(D1bProverTask::TuplePublic {
        wit_cols: vec![
            &rsq_wcols[0],
            &rsq_wcols[1],
            &rsq_wcols[2],
            &rsq_wcols[3],
            &rsq_wcols[4],
        ],
        pub_cols: vec![
            &luts.rsqrt_norm_cols[0],
            &luts.rsqrt_norm_cols[1],
            &luts.rsqrt_norm_cols[2],
            &luts.rsqrt_norm_cols[3],
            &luts.rsqrt_norm_cols[4],
        ],
        mult_table: &m2[M2D_MULT_RSQRT],
    });

    let (mut all_d1b_proofs, tup_betas, mut all_d1b_z_leaves) =
        prove_d1b_lockstep_batch_ext10(&d1b_tasks, &mut tr);
    drop(d1b_tasks);
    drop(range_bufs_and_mults);

    let lut_vec: Vec<D1bRangeExt10Proof> = all_d1b_proofs.split_off(range_plans.len());
    let lut_z_vec: Vec<Vec<Ext10>> = all_d1b_z_leaves.split_off(range_plans.len());
    let lut_d1b_proofs: [D1bRangeExt10Proof; 5] = lut_vec.try_into().ok().unwrap();
    let [z_silu, z_sig, z_sp, z_en, z_rsq]: [Vec<Ext10>; 5] = lut_z_vec.try_into().ok().unwrap();
    let beta_rsq = tup_betas[4];

    let mut tctx = TermProveCtx {
        term_evs: Vec::with_capacity(128),
        online_claims: [Vec::new(), Vec::new(), Vec::new(), Vec::new()],
        weight_claims: Vec::with_capacity(32),
        weight_matmul_proofs: Vec::with_capacity(19),
        pub_ind_proofs: Vec::with_capacity(16),
        sec_sec_proofs: Vec::with_capacity(29),
    };

    let mats_all = [&m0, &m1, &m2, &m3];
    let gm_specs_ref: &[GMaskSpecExt10] = &gm_specs;
    let gm_limb_ids = M2D_GM_LIMBS;

    let mut d1b_evs: Vec<Ext10> = Vec::with_capacity(48);
    for (b_idx, ((pl, prf), z_leaf)) in range_plans
        .iter()
        .zip(all_d1b_proofs.iter())
        .zip(all_d1b_z_leaves.iter())
        .enumerate()
    {
        tctx.online_claims[2].push(JointLinearClaimExt10::point_eval(
            M2D_RANGE_MULT_BASE + b_idx,
            z_leaf[..pl.m_tab].to_vec(),
            prf.mult_leaf_eval,
        ));
        let mut by_mat: [Vec<LinearTermExt10>; 4] =
            [Vec::new(), Vec::new(), Vec::new(), Vec::new()];
        let mut mat_vals = [Ext10::ZERO; 4];
        for sl in &pl.slices {
            let prefix = sl.base_cell >> sl.m_vars;
            let mut pref_ev = Ext10::ONE;
            for (b, &zb) in z_leaf[sl.m_vars..pl.m_wit].iter().enumerate() {
                let bit = (prefix >> b) & 1;
                pref_ev = pref_ev.mul(if bit == 1 { zb } else { Ext10::ONE.sub(zb) });
            }
            let sub_pt = z_leaf[..sl.m_vars].to_vec();
            let s_val = mle_eval_bb_at_ext10(&mats_all[sl.mat_id][sl.subtable], &sub_pt);
            mat_vals[sl.mat_id] = mat_vals[sl.mat_id].add(pref_ev.mul(s_val));
            by_mat[sl.mat_id].push(LinearTermExt10::PointEval {
                subtable: sl.subtable,
                point: sub_pt,
                weight: pref_ev,
            });
        }
        for m_id in 0..4 {
            if !by_mat[m_id].is_empty() {
                let mv = mat_vals[m_id];
                d1b_evs.push(mv);
                tctx.online_claims[m_id].push(JointLinearClaimExt10 {
                    terms: std::mem::take(&mut by_mat[m_id]),
                    rhs: mv,
                });
            }
        }
    }

    tctx.online_claims[2].push(JointLinearClaimExt10::point_eval(
        M2D_MULT_SILU,
        z_silu[..15].to_vec(),
        lut_d1b_proofs[0].mult_leaf_eval,
    ));
    tctx.online_claims[2].push(JointLinearClaimExt10::point_eval(
        M2D_MULT_SIG,
        z_sig[..15].to_vec(),
        lut_d1b_proofs[1].mult_leaf_eval,
    ));
    tctx.online_claims[2].push(JointLinearClaimExt10::point_eval(
        M2D_MULT_SP,
        z_sp[..15].to_vec(),
        lut_d1b_proofs[2].mult_leaf_eval,
    ));
    tctx.online_claims[2].push(JointLinearClaimExt10::point_eval(
        M2D_MULT_EXPNEG,
        z_en[..15].to_vec(),
        lut_d1b_proofs[3].mult_leaf_eval,
    ));
    tctx.online_claims[2].push(JointLinearClaimExt10::point_eval(
        M2D_MULT_RSQRT,
        z_rsq[..17].to_vec(),
        lut_d1b_proofs[4].mult_leaf_eval,
    ));

    let push_d1b_eval = |mat_id: usize,
                         st: usize,
                         pt: Vec<Ext10>,
                         evs: &mut Vec<Ext10>,
                         onl_cl: &mut [Vec<JointLinearClaimExt10>; 4]| {
        let v = mle_eval_bb_at_ext10(&mats_all[mat_id][st], &pt);
        evs.push(v);
        onl_cl[mat_id].push(JointLinearClaimExt10::point_eval(st, pt, v));
    };
    push_d1b_eval(
        0,
        M0_CONV_PRE,
        z_silu[..22].to_vec(),
        &mut d1b_evs,
        &mut tctx.online_claims,
    );
    push_d1b_eval(
        0,
        M0_CONV_SILU,
        z_silu[..22].to_vec(),
        &mut d1b_evs,
        &mut tctx.online_claims,
    );
    push_d1b_eval(
        2,
        M2_MLP_GATE,
        z_silu[..21].to_vec(),
        &mut d1b_evs,
        &mut tctx.online_claims,
    );
    push_d1b_eval(
        2,
        M2_GATE_SILU,
        z_silu[..21].to_vec(),
        &mut d1b_evs,
        &mut tctx.online_claims,
    );
    push_d1b_eval(
        0,
        M0_Z_PROJ,
        z_silu[..20].to_vec(),
        &mut d1b_evs,
        &mut tctx.online_claims,
    );
    push_d1b_eval(
        0,
        M0_Z_SILU,
        z_silu[..20].to_vec(),
        &mut d1b_evs,
        &mut tctx.online_claims,
    );

    push_d1b_eval(
        1,
        M1_GATE,
        z_sig[..18].to_vec(),
        &mut d1b_evs,
        &mut tctx.online_claims,
    );
    push_d1b_eval(
        1,
        M1_SIG_GATE,
        z_sig[..18].to_vec(),
        &mut d1b_evs,
        &mut tctx.online_claims,
    );
    push_d1b_eval(
        0,
        M0_B_PROJ,
        z_sig[..13].to_vec(),
        &mut d1b_evs,
        &mut tctx.online_claims,
    );
    push_d1b_eval(
        0,
        M0_BETA_Q10,
        z_sig[..13].to_vec(),
        &mut d1b_evs,
        &mut tctx.online_claims,
    );

    push_d1b_eval(
        0,
        M0_SP_IN,
        z_sp[..13].to_vec(),
        &mut d1b_evs,
        &mut tctx.online_claims,
    );
    push_d1b_eval(
        0,
        M0_SP_Q8,
        z_sp[..13].to_vec(),
        &mut d1b_evs,
        &mut tctx.online_claims,
    );

    push_d1b_eval(
        1,
        M1_U_SM,
        z_en[..14].to_vec(),
        &mut d1b_evs,
        &mut tctx.online_claims,
    );
    push_d1b_eval(
        1,
        M1_E_SM_RAW,
        z_en[..14].to_vec(),
        &mut d1b_evs,
        &mut tctx.online_claims,
    );
    push_d1b_eval(
        0,
        M0_G_EXP,
        z_en[..13].to_vec(),
        &mut d1b_evs,
        &mut tctx.online_claims,
    );
    push_d1b_eval(
        0,
        M0_ALPHA_Q12,
        z_en[..13].to_vec(),
        &mut d1b_evs,
        &mut tctx.online_claims,
    );

    {
        let mut terms = Vec::with_capacity(15);
        let mut bp = Ext10::ONE;
        for &co in &col_offs {
            for &(grp, dst_off, len) in &rsq_srcs {
                let mv = len.trailing_zeros() as usize;
                let prefix = dst_off >> mv;
                let mut pref = bp;
                for (b, &zb) in z_rsq[mv..17].iter().enumerate() {
                    let bit = (prefix >> b) & 1;
                    pref = pref.mul(if bit == 1 { zb } else { Ext10::ONE.sub(zb) });
                }
                terms.push(LinearTermExt10::PointEval {
                    subtable: grp * RGRP_STRIDE + co,
                    point: z_rsq[..mv].to_vec(),
                    weight: pref,
                });
            }
            bp = bp.mul(beta_rsq);
        }
        let used = (1usize << 14) + (1usize << 11) + (1usize << 10);
        let pad_ind = Ext10::ONE.sub(eval_lt_const_mle(&z_rsq, used));
        let rhs_rsq = lut_d1b_proofs[4].rem_leaf_eval.sub(beta_rsq.mul(pad_ind));
        tctx.online_claims[3].push(JointLinearClaimExt10 {
            terms,
            rhs: rhs_rsq,
        });
    }
    tr.absorb_ext10_slice(b"d1b_weld_evs", &d1b_evs);

    // Clone `z_tr` at post-`D1b` state to squeeze all initial `z_*` points in ONE verifier round!
    let mut z_tr = tr.clone();
    let base_z_oracle = z_tr.oracle_calls();

    let mut init_evs: Vec<Ext10> = Vec::with_capacity(128);
    let eval_init = |mat_id: usize, st: usize, pt: &[Ext10], evs: &mut Vec<Ext10>| -> Ext10 {
        let v = mle_eval_bb_at_ext10(&mats_all[mat_id][st], pt);
        evs.push(v);
        v
    };

    type FinishFn<'a> = Box<dyn FnOnce(SolvedEinSumExt10, &mut TermProveCtx) + 'a>;
    let mut ein_inputs: Vec<EinSumProverInput> = Vec::with_capacity(64);
    let mut ein_finishes: Vec<FinishFn<'_>> = Vec::with_capacity(64);

    // Step C: `19` `weight_matmul_proofs`:
    struct MatmulJob<'a> {
        spec: &'a str,
        x_mat: usize,
        x_st: usize,
        x_layer_map: Option<&'a [usize]>,
        wst: usize,
        y_mat: usize,
        y_st: usize,
        rem_st: usize,
        log_d: usize,
        log_j: usize,
        log_l: usize,
    }
    const MLP_LN2_SLOTS: [usize; NUM_LAYERS] = [
        32, 33, 34, 35, 36, 37, 38, 39, 40, 41, 42, 43, 44, 45, 46, 47, 48, 49, 50, 51, 52, 53, 54,
        55,
    ];

    let mm_jobs = [
        MatmulJob {
            spec: "wm_gdn_qkv",
            x_mat: 3,
            x_st: RGRP_YOUT,
            x_layer_map: Some(&GDN_LAYER_INDICES),
            wst: WST_GDN_QKV,
            y_mat: 0,
            y_st: M0_QKV,
            rem_st: M0_REM_QKV,
            log_d: 10,
            log_j: 13,
            log_l: 5,
        },
        MatmulJob {
            spec: "wm_gdn_z",
            x_mat: 3,
            x_st: RGRP_YOUT,
            x_layer_map: Some(&GDN_LAYER_INDICES),
            wst: WST_GDN_Z,
            y_mat: 0,
            y_st: M0_Z_PROJ,
            rem_st: M0_REM_Z,
            log_d: 10,
            log_j: 11,
            log_l: 5,
        },
        MatmulJob {
            spec: "wm_gdn_b",
            x_mat: 3,
            x_st: RGRP_YOUT,
            x_layer_map: Some(&GDN_LAYER_INDICES),
            wst: WST_GDN_B,
            y_mat: 0,
            y_st: M0_B_PROJ,
            rem_st: M0_REM_B,
            log_d: 10,
            log_j: 4,
            log_l: 5,
        },
        MatmulJob {
            spec: "wm_gdn_a",
            x_mat: 3,
            x_st: RGRP_YOUT,
            x_layer_map: Some(&GDN_LAYER_INDICES),
            wst: WST_GDN_A,
            y_mat: 0,
            y_st: M0_A_PROJ,
            rem_st: M0_REM_A,
            log_d: 10,
            log_j: 4,
            log_l: 5,
        },
        MatmulJob {
            spec: "wm_gdn_out",
            x_mat: 0,
            x_st: M0_GATED,
            x_layer_map: None,
            wst: WST_GDN_OUT,
            y_mat: 0,
            y_st: M0_ATTN_OUT,
            rem_st: M0_REM_OUT,
            log_d: 11,
            log_j: 10,
            log_l: 5,
        },
        MatmulJob {
            spec: "wm_gqa_q",
            x_mat: 3,
            x_st: RGRP_YOUT,
            x_layer_map: Some(&GQA_LAYER_INDICES),
            wst: WST_GQA_Q,
            y_mat: 1,
            y_st: M1_Q_RAW,
            rem_st: M1_REM_Q,
            log_d: 10,
            log_j: 11,
            log_l: 3,
        },
        MatmulJob {
            spec: "wm_gqa_gate",
            x_mat: 3,
            x_st: RGRP_YOUT,
            x_layer_map: Some(&GQA_LAYER_INDICES),
            wst: WST_GQA_GATE,
            y_mat: 1,
            y_st: M1_GATE,
            rem_st: M1_REM_GATE,
            log_d: 10,
            log_j: 11,
            log_l: 3,
        },
        MatmulJob {
            spec: "wm_gqa_k",
            x_mat: 3,
            x_st: RGRP_YOUT,
            x_layer_map: Some(&GQA_LAYER_INDICES),
            wst: WST_GQA_K,
            y_mat: 1,
            y_st: M1_K_RAW,
            rem_st: M1_REM_K,
            log_d: 10,
            log_j: 9,
            log_l: 3,
        },
        MatmulJob {
            spec: "wm_gqa_v",
            x_mat: 3,
            x_st: RGRP_YOUT,
            x_layer_map: Some(&GQA_LAYER_INDICES),
            wst: WST_GQA_V,
            y_mat: 1,
            y_st: M1_V_PROJ,
            rem_st: M1_REM_V,
            log_d: 10,
            log_j: 9,
            log_l: 3,
        },
        MatmulJob {
            spec: "wm_gqa_o",
            x_mat: 1,
            x_st: M1_AO_G,
            x_layer_map: None,
            wst: WST_GQA_O,
            y_mat: 1,
            y_st: M1_ATTN_OUT,
            rem_st: M1_REM_OUT,
            log_d: 11,
            log_j: 10,
            log_l: 3,
        },
        MatmulJob {
            spec: "wm_mlp_gate",
            x_mat: 3,
            x_st: RGRP_YOUT,
            x_layer_map: Some(&MLP_LN2_SLOTS),
            wst: WST_MLP_GATE,
            y_mat: 2,
            y_st: M2_MLP_GATE,
            rem_st: M2_REM_GATE,
            log_d: 10,
            log_j: 12,
            log_l: 5,
        },
        MatmulJob {
            spec: "wm_mlp_up",
            x_mat: 3,
            x_st: RGRP_YOUT,
            x_layer_map: Some(&MLP_LN2_SLOTS),
            wst: WST_MLP_UP,
            y_mat: 2,
            y_st: M2_MLP_UP,
            rem_st: M2_REM_UP,
            log_d: 10,
            log_j: 12,
            log_l: 5,
        },
        MatmulJob {
            spec: "wm_mlp_down",
            x_mat: 2,
            x_st: M2_SWIGLU,
            x_layer_map: None,
            wst: WST_MLP_DOWN,
            y_mat: 2,
            y_st: M2_MLP_OUT,
            rem_st: M2_REM_MLPOUT,
            log_d: 12,
            log_j: 10,
            log_l: 5,
        },
    ];

    for job in &mm_jobs {
        let z_j = z_tr.squeeze_ext10_vec(b"mm_zj", job.log_j, true);
        let z_t = z_tr.squeeze_ext10_vec(b"mm_zt", LOG_SEQ, true);
        let z_l = z_tr.squeeze_ext10_vec(b"mm_zl", job.log_l, true);
        let y_pt = concat_pts(&[&z_j, &z_t, &z_l]);
        let y_ev = eval_init(job.y_mat, job.y_st, &y_pt, &mut init_evs);
        let r_ev = eval_init(job.y_mat, job.rem_st, &y_pt, &mut init_evs);

        let w_folded =
            weights.fold_mid_weight_for_einsum(job.wst, job.log_d, job.log_j, job.log_l, &z_j);
        let x_folded = if let Some(slot_map) = job.x_layer_map {
            let d_len = 1usize << job.log_d;
            let l_len = 1usize << job.log_l;
            let eq_t = build_eq_table_lsb_ext10(&z_t);
            let mut xf = vec![Ext10::ZERO; l_len * d_len];
            for (li, &slot) in slot_map.iter().enumerate() {
                for (t, &ew) in eq_t.iter().enumerate() {
                    let base = (t + (slot << LOG_SEQ)) << job.log_d;
                    let sl = &m3[RGRP_YOUT][base..base + d_len];
                    for d in 0..d_len {
                        xf[li + (d << job.log_l)] =
                            xf[li + (d << job.log_l)].add(ew.scale_bb(sl[d]));
                    }
                }
            }
            xf
        } else {
            fold_mid_u32_for_einsum(
                &mats_all[job.x_mat][job.x_st],
                job.log_d,
                LOG_SEQ,
                job.log_l,
                &z_t,
            )
        };

        let (spec, x_mat, x_st, x_lmap, wst, y_mat, y_st, rem_st, log_l) = (
            job.spec,
            job.x_mat,
            job.x_st,
            job.x_layer_map,
            job.wst,
            job.y_mat,
            job.y_st,
            job.rem_st,
            job.log_l,
        );
        ein_inputs.push(EinSumProverInput {
            left_tab: x_folded,
            right_tab: w_folded,
            mu_s: job.log_l,
            kappa: job.log_d,
            z_s: z_l.clone(),
            spec_name: spec.to_string(),
        });
        let m3_ref = &m3;
        ein_finishes.push(Box::new(move |sol, tc| {
            tc.online_claims[y_mat].push(JointLinearClaimExt10::point_eval(
                y_st,
                y_pt.clone(),
                y_ev,
            ));
            tc.online_claims[y_mat].push(JointLinearClaimExt10::point_eval(rem_st, y_pt, r_ev));
            let SolvedEinSumExt10 {
                prf,
                rho,
                challenges: ch,
                right_at_r: w_at_r,
                term,
                ..
            } = sol;
            let (r_l, r_d) = (&ch[..log_l], &ch[log_l..]);
            tc.weight_claims.push(PublicWeightClaim24L::point_eval(
                wst,
                concat_pts(&[r_d, &z_j, r_l]),
                w_at_r,
            ));
            let (w_sum, w_at) = GMaskExt10::build_spec_weights(gm_specs_ref, spec, &ch);
            tc.online_claims[2].push(JointLinearClaimExt10::gmask_sum_claim(
                gm_limb_ids,
                &w_sum,
                prf.gmask_sum,
            ));
            let scale_x = eq_mle_ext10(&z_l, r_l).mul(w_at_r);
            if let Some(slot_map) = x_lmap {
                let eq_rl = build_eq_table_lsb_ext10(r_l);
                let mut x_val = Ext10::ZERO;
                let mut x_terms = Vec::with_capacity(slot_map.len());
                for (li, &slot) in slot_map.iter().enumerate() {
                    let pt = concat_pts(&[r_d, &z_t, &bits_to_ext10(slot, 6)]);
                    let v = mle_eval_bb_at_ext10(&m3_ref[RGRP_YOUT], &pt);
                    x_val = x_val.add(eq_rl[li].mul(v));
                    x_terms.push(LinearTermExt10::PointEval {
                        subtable: RGRP_YOUT,
                        point: pt,
                        weight: eq_rl[li],
                    });
                }
                tc.term_evs.push(x_val);
                tc.online_claims[3].push(JointLinearClaimExt10 {
                    terms: x_terms,
                    rhs: x_val,
                });
                tc.online_claims[2].push(JointLinearClaimExt10::hvzk_terminal_weld(
                    Vec::new(),
                    gm_limb_ids,
                    &w_at,
                    rho,
                    term.sub(scale_x.mul(x_val)),
                ));
            } else if x_mat == 2 {
                tc.online_claims[2].push(JointLinearClaimExt10::hvzk_terminal_weld(
                    vec![LinearTermExt10::PointEval {
                        subtable: x_st,
                        point: concat_pts(&[r_d, &z_t, r_l]),
                        weight: scale_x,
                    }],
                    gm_limb_ids,
                    &w_at,
                    rho,
                    term,
                ));
            } else {
                let xv = tc.push_term_eval(&mats_all, x_mat, x_st, concat_pts(&[r_d, &z_t, r_l]));
                tc.online_claims[2].push(JointLinearClaimExt10::hvzk_terminal_weld(
                    Vec::new(),
                    gm_limb_ids,
                    &w_at,
                    rho,
                    term.sub(scale_x.mul(xv)),
                ));
            }
            tc.weight_matmul_proofs.push(SecPubWeightEinSumOpening {
                prf,
                weight_at_r: w_at_r,
            });
        }));
    }

    // `wm_gdn_conv`:
    {
        let z_c = z_tr.squeeze_ext10_vec(b"conv_zc", 13, true);
        let z_t = z_tr.squeeze_ext10_vec(b"conv_zt", 4, true);
        let z_g = z_tr.squeeze_ext10_vec(b"conv_zg", 5, true);
        let pt_ctg = concat_pts(&[&z_c, &z_t, &z_g]);
        let cp_ev = eval_init(0, M0_CONV_PRE, &pt_ctg, &mut init_evs);
        let rc_ev = eval_init(0, M0_REM_CONV, &pt_ctg, &mut init_evs);

        let eq_t = build_eq_table_lsb_ext10(&z_t);
        let cg_len = 1usize << 18;
        let mut left_conv = vec![Ext10::ZERO; cg_len * 4];
        let mut right_conv = vec![Ext10::ZERO; cg_len * 4];
        for g in 0..GDN_PAD {
            for c in 0..GDN_QKV_PAD {
                let cg = c + (g << 13);
                for kw in 0..4 {
                    let wv = if g < NUM_GDN_LAYERS && c < GDN_QKV_DIM {
                        weights.read_i64(WST_GDN_CONV, kw + (c << 2) + (g << 15))
                    } else {
                        0
                    };
                    right_conv[cg + (kw << 18)] = Ext10::from_bb(bb_from_i64(wv));
                    let mut acc = Ext10::ZERO;
                    for (t, &eq_val) in eq_t.iter().enumerate() {
                        if t + kw >= 3 {
                            let s = t + kw - 3;
                            acc = acc.add(eq_val.scale_bb(m0[M0_QKV][c + (s << 13) + (g << 17)]));
                        }
                    }
                    left_conv[cg + (kw << 18)] = acc;
                }
            }
        }
        let z_cg = concat_pts(&[&z_c, &z_g]);
        ein_inputs.push(EinSumProverInput {
            left_tab: left_conv,
            right_tab: right_conv,
            mu_s: 18,
            kappa: 2,
            z_s: z_cg.clone(),
            spec_name: "wm_gdn_conv".to_string(),
        });
        ein_finishes.push(Box::new(move |sol, tc| {
            tc.online_claims[0].push(JointLinearClaimExt10::point_eval(
                M0_CONV_PRE,
                pt_ctg.clone(),
                cp_ev,
            ));
            tc.online_claims[0].push(JointLinearClaimExt10::point_eval(
                M0_REM_CONV,
                pt_ctg,
                rc_ev,
            ));
            let SolvedEinSumExt10 {
                prf,
                rho,
                challenges: ch,
                left_at_r: l_at_r,
                right_at_r: w_at_r,
                term,
            } = sol;
            let (r_c, r_g, r_kw) = (&ch[..13], &ch[13..18], &ch[18..20]);
            tc.weight_claims.push(PublicWeightClaim24L::point_eval(
                WST_GDN_CONV,
                concat_pts(&[r_kw, r_c, r_g]),
                w_at_r,
            ));
            tc.term_evs.push(l_at_r);
            let eq_kw = build_eq_table_lsb_ext10(r_kw);
            let mut s_terms = Vec::with_capacity(16);
            for s in 0..16 {
                let mut wt = Ext10::ZERO;
                for kw in 0..4 {
                    if s + 3 >= kw && s + 3 - kw < 16 {
                        wt = wt.add(eq_kw[kw].mul(eq_t[s + 3 - kw]));
                    }
                }
                s_terms.push(LinearTermExt10::PointEval {
                    subtable: M0_QKV,
                    point: concat_pts(&[r_c, &bits_to_ext10(s, 4), r_g]),
                    weight: wt,
                });
            }
            tc.online_claims[0].push(JointLinearClaimExt10 {
                terms: s_terms,
                rhs: l_at_r,
            });
            let (w_sum, w_at) = GMaskExt10::build_spec_weights(gm_specs_ref, "wm_gdn_conv", &ch);
            tc.online_claims[2].push(JointLinearClaimExt10::gmask_sum_claim(
                gm_limb_ids,
                &w_sum,
                prf.gmask_sum,
            ));
            tc.online_claims[2].push(JointLinearClaimExt10::hvzk_terminal_weld(
                Vec::new(),
                gm_limb_ids,
                &w_at,
                rho,
                term.sub(eq_mle_ext10(&z_cg, &ch[..18]).mul(l_at_r).mul(w_at_r)),
            ));
            tc.weight_matmul_proofs.push(SecPubWeightEinSumOpening {
                prf,
                weight_at_r: w_at_r,
            });
        }));
    }

    // `wm_gdn_sp_alog`:
    {
        let z_h = z_tr.squeeze_ext10_vec(b"spa_zh", 4, true);
        let z_t = z_tr.squeeze_ext10_vec(b"spa_zt", 4, true);
        let z_g = z_tr.squeeze_ext10_vec(b"spa_zg", 5, true);
        let pt13 = concat_pts(&[&z_h, &z_t, &z_g]);
        let ge_ev = eval_init(0, M0_G_EXP, &pt13, &mut init_evs);
        let rg_ev = eval_init(0, M0_REM_GEXP, &pt13, &mut init_evs);

        let eq_t = build_eq_table_lsb_ext10(&z_t);
        let mut left_hg = vec![Ext10::ZERO; 512];
        let mut right_hg = vec![Ext10::ZERO; 512];
        for g in 0..GDN_PAD {
            for h in 0..GDN_H {
                let hg = h + (g << 4);
                right_hg[hg] = Ext10::from_bb(bb_from_i64(weights.read_i64(WST_GDN_ALOG, hg)));
                let mut s = Ext10::ZERO;
                for t in 0..16 {
                    s = s.add(eq_t[t].scale_bb(m0[M0_SP_Q8][h + (t << 4) + (g << 8)]));
                }
                left_hg[hg] = s;
            }
        }
        let z_hg = concat_pts(&[&z_h, &z_g]);
        ein_inputs.push(EinSumProverInput {
            left_tab: left_hg,
            right_tab: right_hg,
            mu_s: 9,
            kappa: 0,
            z_s: z_hg.clone(),
            spec_name: "wm_gdn_sp_alog".to_string(),
        });
        ein_finishes.push(Box::new(move |sol, tc| {
            tc.online_claims[0].push(JointLinearClaimExt10::point_eval(
                M0_G_EXP,
                pt13.clone(),
                ge_ev,
            ));
            tc.online_claims[0].push(JointLinearClaimExt10::point_eval(M0_REM_GEXP, pt13, rg_ev));
            let SolvedEinSumExt10 {
                prf,
                rho,
                challenges: ch,
                right_at_r: w_at_r,
                term,
                ..
            } = sol;
            tc.weight_claims.push(PublicWeightClaim24L::point_eval(
                WST_GDN_ALOG,
                ch.clone(),
                w_at_r,
            ));
            let sp_ev = tc.push_term_eval(
                &mats_all,
                0,
                M0_SP_Q8,
                concat_pts(&[&ch[..4], &z_t, &ch[4..9]]),
            );
            let (w_sum, w_at) = GMaskExt10::build_spec_weights(gm_specs_ref, "wm_gdn_sp_alog", &ch);
            tc.online_claims[2].push(JointLinearClaimExt10::gmask_sum_claim(
                gm_limb_ids,
                &w_sum,
                prf.gmask_sum,
            ));
            tc.online_claims[2].push(JointLinearClaimExt10::hvzk_terminal_weld(
                Vec::new(),
                gm_limb_ids,
                &w_at,
                rho,
                term.sub(eq_mle_ext10(&z_hg, &ch).mul(sp_ev).mul(w_at_r)),
            ));
            tc.weight_matmul_proofs.push(SecPubWeightEinSumOpening {
                prf,
                weight_at_r: w_at_r,
            });
        }));
    }

    // `wm_lm_head`:
    {
        let z_v = z_tr.squeeze_ext10_vec(b"lmh_zv", 18, true);
        let log_ev = eval_init(2, M2_LOGITS, &z_v, &mut init_evs);
        let rlog_ev = eval_init(2, M2_REM_LOGITS, &z_v, &mut init_evs);
        let darg_ev = eval_init(2, M2_DIFF_ARGMAX, &z_v, &mut init_evs);
        let vstar_bits = bits_to_ext10(wit.emitted_token_id as usize, 18);
        let max_bb = Ext10::from_bb(bb_from_i64(wit.claimed_max_logit as i64));

        let w_emb_folded = weights.fold_mid_weight_for_einsum(WST_EMBED, 10, 18, 0, &z_v);
        let row_last = 15 + (24 << 4);
        let x_fin: Vec<Ext10> = (0..D_MODEL)
            .map(|d| Ext10::from_bb(m3[RGRP_YOUT][d + (row_last << 10)]))
            .collect();
        let z_half = [Ext10::from_bb(INV2_BB)];
        ein_inputs.push(EinSumProverInput {
            left_tab: x_fin,
            right_tab: w_emb_folded,
            mu_s: 1,
            kappa: 9,
            z_s: z_half.to_vec(),
            spec_name: "wm_lm_head".to_string(),
        });
        ein_finishes.push(Box::new(move |sol, tc| {
            tc.online_claims[2].push(JointLinearClaimExt10::point_eval(
                M2_LOGITS,
                z_v.clone(),
                log_ev,
            ));
            tc.online_claims[2].push(JointLinearClaimExt10::point_eval(
                M2_REM_LOGITS,
                z_v.clone(),
                rlog_ev,
            ));
            tc.online_claims[2].push(JointLinearClaimExt10::point_eval(
                M2_DIFF_ARGMAX,
                z_v.clone(),
                darg_ev,
            ));
            tc.online_claims[2].push(JointLinearClaimExt10::point_eval(
                M2_LOGITS, vstar_bits, max_bb,
            ));
            let SolvedEinSumExt10 {
                prf,
                rho,
                challenges: ch,
                right_at_r: w_at_r,
                term,
                ..
            } = sol;
            tc.weight_claims.push(PublicWeightClaim24L::point_eval(
                WST_EMBED,
                concat_pts(&[&ch, &z_v]),
                w_at_r,
            ));
            let t15_s24 = concat_pts(&[&ch, &bits_to_ext10(15, 4), &bits_to_ext10(24, 6)]);
            let x_ev = tc.push_term_eval(&mats_all, 3, RGRP_YOUT, t15_s24);
            let (w_sum, w_at) = GMaskExt10::build_spec_weights(gm_specs_ref, "wm_lm_head", &ch);
            tc.online_claims[2].push(JointLinearClaimExt10::gmask_sum_claim(
                gm_limb_ids,
                &w_sum,
                prf.gmask_sum,
            ));
            tc.online_claims[2].push(JointLinearClaimExt10::hvzk_terminal_weld(
                Vec::new(),
                gm_limb_ids,
                &w_at,
                rho,
                term.sub(eq_mle_ext10(&z_half, &ch[..1]).mul(x_ev).mul(w_at_r)),
            ));
            tc.weight_matmul_proofs.push(SecPubWeightEinSumOpening {
                prf,
                weight_at_r: w_at_r,
            });
        }));
    }

    // `wm_rms{0,1,2}_gain`:
    for (g_idx, cfg) in RMS_CFGS.iter().enumerate() {
        let spec = ["wm_rms0_gain", "wm_rms1_gain", "wm_rms2_gain"][g_idx];
        let mf = cfg.log_d + cfg.m_row;
        let z_full = z_tr.squeeze_ext10_vec(b"rmsg_zf", mf, true);
        let b = cfg.grp * RGRP_STRIDE;
        let y_ev = eval_init(3, b + RGRP_YOUT, &z_full, &mut init_evs);
        let ry_ev = eval_init(3, b + RGRP_RY, &z_full, &mut init_evs);

        let full_len = 1usize << mf;
        let uq9_ext: Vec<Ext10> = m3[b + RGRP_UQ9]
            .par_iter()
            .map(|&v| Ext10::from_bb(v))
            .collect();
        let wgain_ext: Vec<Ext10> = (0..full_len)
            .into_par_iter()
            .map(|idx| {
                let d = idx & ((1usize << cfg.log_d) - 1);
                let row = idx >> cfg.log_d;
                let w_slot = match g_idx {
                    0 => row >> 4,
                    1 => row >> 8,
                    _ => (row & 15) + ((row >> 8) << 4),
                };
                Ext10::from_bb(bb_from_i64(
                    weights.read_i64(cfg.wst_gain, d + (w_slot << cfg.log_d)),
                ))
            })
            .collect();
        ein_inputs.push(EinSumProverInput {
            left_tab: uq9_ext,
            right_tab: wgain_ext,
            mu_s: mf,
            kappa: 0,
            z_s: z_full.clone(),
            spec_name: spec.to_string(),
        });
        let wst_gain = cfg.wst_gain;
        ein_finishes.push(Box::new(move |sol, tc| {
            tc.online_claims[3].push(JointLinearClaimExt10::point_eval(
                b + RGRP_YOUT,
                z_full.clone(),
                y_ev,
            ));
            tc.online_claims[3].push(JointLinearClaimExt10::point_eval(
                b + RGRP_RY,
                z_full.clone(),
                ry_ev,
            ));
            let SolvedEinSumExt10 {
                prf,
                rho,
                challenges: ch,
                right_at_r: w_at_r,
                term,
                ..
            } = sol;
            let w_pt = match g_idx {
                0 => concat_pts(&[&ch[..10], &ch[14..20]]),
                1 => concat_pts(&[&ch[..7], &ch[15..21]]),
                _ => concat_pts(&[&ch[..8], &ch[8..12], &ch[16..19]]),
            };
            tc.weight_claims
                .push(PublicWeightClaim24L::point_eval(wst_gain, w_pt, w_at_r));
            let u_ev = tc.push_term_eval(&mats_all, 3, b + RGRP_UQ9, ch.clone());
            let (w_sum, w_at) = GMaskExt10::build_spec_weights(gm_specs_ref, spec, &ch);
            tc.online_claims[2].push(JointLinearClaimExt10::gmask_sum_claim(
                gm_limb_ids,
                &w_sum,
                prf.gmask_sum,
            ));
            tc.online_claims[2].push(JointLinearClaimExt10::hvzk_terminal_weld(
                Vec::new(),
                gm_limb_ids,
                &w_at,
                rho,
                term.sub(eq_mle_ext10(&z_full, &ch).mul(u_ev).mul(w_at_r)),
            ));
            tc.weight_matmul_proofs.push(SecPubWeightEinSumOpening {
                prf,
                weight_at_r: w_at_r,
            });
        }));
    }

    // Step D: `16` `pub_ind_proofs`:
    type ExtraPiFn = Box<dyn FnOnce(&[Ext10], Ext10, &mut TermProveCtx) + 'static>;
    let mut enqueue_wit_pub = |spec: &'static str,
                               init_claims: Vec<(usize, usize, Vec<Ext10>, Ext10)>,
                               wit_mat: usize,
                               wit_st: usize,
                               wit_override: Option<Vec<Ext10>>,
                               wit_pt_map: Option<WitPtMapFn>,
                               pub_vec: Vec<Ext10>,
                               z_s: Vec<Ext10>,
                               extra_after: Option<ExtraPiFn>| {
        let m = z_s.len();
        let w_ext: Vec<Ext10> = wit_override.unwrap_or_else(|| {
            mats_all[wit_mat][wit_st]
                .par_iter()
                .map(|&v| Ext10::from_bb(v))
                .collect()
        });
        ein_inputs.push(EinSumProverInput {
            left_tab: w_ext,
            right_tab: pub_vec,
            mu_s: m,
            kappa: 0,
            z_s: z_s.clone(),
            spec_name: spec.to_string(),
        });
        ein_finishes.push(Box::new(move |sol, tc| {
            for (cm, cs, cpt, cev) in init_claims {
                tc.online_claims[cm].push(JointLinearClaimExt10::point_eval(cs, cpt, cev));
            }
            let SolvedEinSumExt10 {
                prf,
                rho,
                challenges: ch,
                left_at_r: w_at_r,
                right_at_r: p_at_r,
                term,
            } = sol;
            let (w_sum, w_at) = GMaskExt10::build_spec_weights(gm_specs_ref, spec, &ch);
            tc.online_claims[2].push(JointLinearClaimExt10::gmask_sum_claim(
                gm_limb_ids,
                &w_sum,
                prf.gmask_sum,
            ));
            let scale = eq_mle_ext10(&z_s, &ch).mul(p_at_r);
            let mapped_pt = wit_pt_map.map_or_else(|| ch.clone(), |f| f(&ch));
            if wit_mat == 2 && wit_st < 999 {
                tc.online_claims[2].push(JointLinearClaimExt10::hvzk_terminal_weld(
                    vec![LinearTermExt10::PointEval {
                        subtable: wit_st,
                        point: mapped_pt,
                        weight: scale,
                    }],
                    gm_limb_ids,
                    &w_at,
                    rho,
                    term,
                ));
            } else if wit_st < 999 {
                let wev = tc.push_term_eval(&mats_all, wit_mat, wit_st, mapped_pt);
                tc.online_claims[2].push(JointLinearClaimExt10::hvzk_terminal_weld(
                    Vec::new(),
                    gm_limb_ids,
                    &w_at,
                    rho,
                    term.sub(scale.mul(wev)),
                ));
            } else {
                tc.term_evs.push(w_at_r);
                tc.online_claims[2].push(JointLinearClaimExt10::hvzk_terminal_weld(
                    Vec::new(),
                    gm_limb_ids,
                    &w_at,
                    rho,
                    term.sub(scale.mul(w_at_r)),
                ));
            }
            if let Some(f_extra) = extra_after {
                f_extra(&ch, w_at_r, tc);
            }
            tc.pub_ind_proofs.push(prf);
        }));
    };

    let mut bad_gamma = vec![Ext10::ZERO; 1 << 17];
    let mut bad_lwy = vec![Ext10::ZERO; 1 << 17];
    let mut bad_awy = vec![Ext10::ZERO; 1 << 17];
    for g in 0..32 {
        for j in 0..16 {
            for i in 0..16 {
                let ge = g < 18 && i >= j;
                let gt = g < 18 && i > j;
                for h in 0..16 {
                    let idx = h + (i << 4) + (j << 8) + (g << 12);
                    if !ge {
                        bad_gamma[idx] = Ext10::ONE;
                        bad_awy[idx] = Ext10::ONE;
                    }
                    if !gt {
                        bad_lwy[idx] = Ext10::ONE;
                    }
                }
            }
        }
    }
    let z_g1 = z_tr.squeeze_ext10_vec(b"pi_zg1", 17, true);
    enqueue_wit_pub(
        "pi_gdn_gamma_zc",
        Vec::new(),
        0,
        M0_GAMMA,
        None,
        None,
        bad_gamma,
        z_g1,
        None,
    );
    let z_g2 = z_tr.squeeze_ext10_vec(b"pi_zg2", 17, true);
    enqueue_wit_pub(
        "pi_gdn_lwy_slt",
        Vec::new(),
        0,
        M0_L_WY,
        None,
        None,
        bad_lwy,
        z_g2,
        None,
    );
    let z_g3 = z_tr.squeeze_ext10_vec(b"pi_zg3", 17, true);
    enqueue_wit_pub(
        "pi_gdn_awy_ut",
        Vec::new(),
        0,
        M0_A_WY,
        None,
        None,
        bad_awy,
        z_g3,
        None,
    );

    {
        let z_rq = z_tr.squeeze_ext10_vec(b"rope_zq", 18, true);
        let qhr_ev = eval_init(1, M1_QH_R, &z_rq, &mut init_evs);
        let rrq_ev = eval_init(1, M1_REM_ROPE_Q, &z_rq, &mut init_evs);
        let b2 = 2 * RGRP_STRIDE;
        let qnorm_18: Vec<Ext10> = (0..(1 << 18))
            .map(|idx| {
                let dh = idx & 255;
                let hq = (idx >> 8) & 7;
                let t = (idx >> 11) & 15;
                let q = idx >> 15;
                Ext10::from_bb(m3[b2 + RGRP_YOUT][dh + (hq << 8) + (t << 12) + (q << 16)])
            })
            .collect();
        let qswap_18: Vec<Ext10> = (0..(1 << 18)).map(|idx| qnorm_18[idx ^ 32]).collect();
        let rdiag_18: Vec<Ext10> = (0..(1 << 18))
            .map(|idx| {
                let dh = idx & 255;
                let t = (idx >> 11) & 15;
                let q = idx >> 15;
                if q < 6 {
                    Ext10::from_bb(luts.rope_diag_bb[dh + (t << 8)])
                } else {
                    Ext10::ZERO
                }
            })
            .collect();
        let rcross_18: Vec<Ext10> = (0..(1 << 18))
            .map(|idx| {
                let dh = idx & 255;
                let t = (idx >> 11) & 15;
                let q = idx >> 15;
                if q < 6 {
                    Ext10::from_bb(luts.rope_cross_bb[dh + (t << 8)])
                } else {
                    Ext10::ZERO
                }
            })
            .collect();
        let eq_zrq = build_eq_table_lsb_ext10(&z_rq);
        let cl_qd: Ext10 = (0..(1 << 18))
            .into_par_iter()
            .map(|i| eq_zrq[i].mul(qnorm_18[i]).mul(rdiag_18[i]))
            .reduce(|| Ext10::ZERO, |a, b| a.add(b));
        init_evs.push(cl_qd);
        fn map_q18_to_rms(ch: &[Ext10]) -> Vec<Ext10> {
            concat_pts(&[
                &ch[..8],
                &ch[8..11],
                &[Ext10::ZERO],
                &ch[11..15],
                &ch[15..18],
            ])
        }
        fn map_q18_swap_to_rms(ch: &[Ext10]) -> Vec<Ext10> {
            concat_pts(&[
                &ch[..5],
                &[Ext10::ONE.sub(ch[5])],
                &ch[6..8],
                &ch[8..11],
                &[Ext10::ZERO],
                &ch[11..15],
                &ch[15..18],
            ])
        }
        enqueue_wit_pub(
            "pi_gqa_rope_q_diag",
            vec![
                (1, M1_QH_R, z_rq.clone(), qhr_ev),
                (1, M1_REM_ROPE_Q, z_rq.clone(), rrq_ev),
            ],
            3,
            b2 + RGRP_YOUT,
            Some(qnorm_18),
            Some(map_q18_to_rms),
            rdiag_18,
            z_rq.clone(),
            None,
        );
        enqueue_wit_pub(
            "pi_gqa_rope_q_cross",
            Vec::new(),
            3,
            b2 + RGRP_YOUT,
            Some(qswap_18),
            Some(map_q18_swap_to_rms),
            rcross_18,
            z_rq,
            None,
        );

        let z_rk = z_tr.squeeze_ext10_vec(b"rope_zk", 16, true);
        let khr_ev = eval_init(1, M1_KH_R, &z_rk, &mut init_evs);
        let rrk_ev = eval_init(1, M1_REM_ROPE_K, &z_rk, &mut init_evs);
        let knorm_16: Vec<Ext10> = (0..(1 << 16))
            .map(|idx| {
                let dh = idx & 255;
                let hk = (idx >> 8) & 1;
                let t = (idx >> 9) & 15;
                let q = idx >> 13;
                Ext10::from_bb(m3[b2 + RGRP_YOUT][dh + ((8 + hk) << 8) + (t << 12) + (q << 16)])
            })
            .collect();
        let kswap_16: Vec<Ext10> = (0..(1 << 16)).map(|idx| knorm_16[idx ^ 32]).collect();
        let rdiag_16: Vec<Ext10> = (0..(1 << 16))
            .map(|idx| {
                let dh = idx & 255;
                let t = (idx >> 9) & 15;
                let q = idx >> 13;
                if q < 6 {
                    Ext10::from_bb(luts.rope_diag_bb[dh + (t << 8)])
                } else {
                    Ext10::ZERO
                }
            })
            .collect();
        let rcross_16: Vec<Ext10> = (0..(1 << 16))
            .map(|idx| {
                let dh = idx & 255;
                let t = (idx >> 9) & 15;
                let q = idx >> 13;
                if q < 6 {
                    Ext10::from_bb(luts.rope_cross_bb[dh + (t << 8)])
                } else {
                    Ext10::ZERO
                }
            })
            .collect();
        let eq_zrk = build_eq_table_lsb_ext10(&z_rk);
        let cl_kd: Ext10 = (0..(1 << 16))
            .into_par_iter()
            .map(|i| eq_zrk[i].mul(knorm_16[i]).mul(rdiag_16[i]))
            .reduce(|| Ext10::ZERO, |a, b| a.add(b));
        init_evs.push(cl_kd);
        fn map_k16_to_rms(ch: &[Ext10]) -> Vec<Ext10> {
            concat_pts(&[
                &ch[..8],
                &[ch[8], Ext10::ZERO, Ext10::ZERO, Ext10::ONE],
                &ch[9..13],
                &ch[13..16],
            ])
        }
        fn map_k16_swap_to_rms(ch: &[Ext10]) -> Vec<Ext10> {
            concat_pts(&[
                &ch[..5],
                &[Ext10::ONE.sub(ch[5])],
                &ch[6..8],
                &[ch[8], Ext10::ZERO, Ext10::ZERO, Ext10::ONE],
                &ch[9..13],
                &ch[13..16],
            ])
        }
        enqueue_wit_pub(
            "pi_gqa_rope_k_diag",
            vec![
                (1, M1_KH_R, z_rk.clone(), khr_ev),
                (1, M1_REM_ROPE_K, z_rk.clone(), rrk_ev),
            ],
            3,
            b2 + RGRP_YOUT,
            Some(knorm_16),
            Some(map_k16_to_rms),
            rdiag_16,
            z_rk.clone(),
            None,
        );
        enqueue_wit_pub(
            "pi_gqa_rope_k_cross",
            Vec::new(),
            3,
            b2 + RGRP_YOUT,
            Some(kswap_16),
            Some(map_k16_swap_to_rms),
            rcross_16,
            z_rk,
            None,
        );
    }

    {
        let mut caus_ind = vec![Ext10::ZERO; 1 << 14];
        let mut non_caus = vec![Ext10::ZERO; 1 << 14];
        for q in 0..8 {
            for hq in 0..8 {
                for ti in 0..16 {
                    for tj in 0..16 {
                        let idx = tj + (ti << 4) + (hq << 8) + (q << 11);
                        if q < 6 && tj <= ti {
                            caus_ind[idx] = Ext10::ONE;
                        } else {
                            non_caus[idx] = Ext10::ONE;
                        }
                    }
                }
            }
        }
        let zc1 = z_tr.squeeze_ext10_vec(b"gqa_zc1", 14, true);
        enqueue_wit_pub(
            "pi_gqa_sc_caus",
            Vec::new(),
            1,
            M1_SC_Q8,
            None,
            None,
            non_caus.clone(),
            zc1,
            None,
        );
        let zc2 = z_tr.squeeze_ext10_vec(b"gqa_zc2", 14, true);
        enqueue_wit_pub(
            "pi_gqa_sel_caus",
            Vec::new(),
            1,
            M1_SEL_MAX,
            None,
            None,
            non_caus.clone(),
            zc2,
            None,
        );

        let zc3 = z_tr.squeeze_ext10_vec(b"gqa_zc3", 14, true);
        let usm_ev = eval_init(1, M1_U_SM, &zc3, &mut init_evs);
        let diff_msc: Vec<Ext10> = (0..(1 << 14))
            .map(|idx| Ext10::from_bb(bsub(m1[M1_M_MAX][idx >> 4], m1[M1_SC_Q8][idx])))
            .collect();
        enqueue_wit_pub(
            "pi_gqa_usm_caus",
            vec![(1, M1_U_SM, zc3.clone(), usm_ev)],
            1,
            999,
            Some(diff_msc),
            None,
            caus_ind.clone(),
            zc3,
            Some(Box::new(|ch3, wr3, tc| {
                tc.online_claims[1].push(JointLinearClaimExt10 {
                    terms: vec![
                        LinearTermExt10::PointEval {
                            subtable: M1_M_MAX,
                            point: ch3[4..].to_vec(),
                            weight: Ext10::ONE,
                        },
                        LinearTermExt10::PointEval {
                            subtable: M1_SC_Q8,
                            point: ch3.to_vec(),
                            weight: Ext10::ONE.neg(),
                        },
                    ],
                    rhs: wr3,
                });
            })),
        );

        let zc4 = z_tr.squeeze_ext10_vec(b"gqa_zc4", 14, true);
        let esm_ev = eval_init(1, M1_E_SM, &zc4, &mut init_evs);
        enqueue_wit_pub(
            "pi_gqa_esm_caus",
            vec![(1, M1_E_SM, zc4.clone(), esm_ev)],
            1,
            M1_E_SM_RAW,
            None,
            None,
            caus_ind.clone(),
            zc4,
            None,
        );

        let zc5 = z_tr.squeeze_ext10_vec(b"gqa_zc5", 14, true);
        enqueue_wit_pub(
            "pi_gqa_psm_caus",
            Vec::new(),
            1,
            M1_P_SM,
            None,
            None,
            non_caus,
            zc5,
            None,
        );

        let zc6 = z_tr.squeeze_ext10_vec(b"gqa_zc6", 14, true);
        let dpsm_ev = eval_init(1, M1_DIFF_PSM, &zc6, &mut init_evs);
        let diff_zrem: Vec<Ext10> = (0..(1 << 14))
            .map(|idx| Ext10::from_bb(bsub(bsub(m1[M1_Z_SM][idx >> 4], 1), m1[M1_REM_PSM][idx])))
            .collect();
        enqueue_wit_pub(
            "pi_gqa_dpsm_caus",
            vec![(1, M1_DIFF_PSM, zc6.clone(), dpsm_ev)],
            1,
            999,
            Some(diff_zrem),
            None,
            caus_ind,
            zc6,
            Some(Box::new(|ch6, wr6, tc| {
                tc.online_claims[1].push(JointLinearClaimExt10 {
                    terms: vec![
                        LinearTermExt10::PointEval {
                            subtable: M1_Z_SM,
                            point: ch6[4..].to_vec(),
                            weight: Ext10::ONE,
                        },
                        LinearTermExt10::PointEval {
                            subtable: M1_REM_PSM,
                            point: ch6.to_vec(),
                            weight: Ext10::ONE.neg(),
                        },
                    ],
                    rhs: wr6.add(Ext10::ONE),
                });
            })),
        );
    }

    for (g_idx, cfg) in RMS_CFGS.iter().enumerate() {
        let spec = ["pi_rms0_dnorm", "pi_rms1_dnorm", "pi_rms2_dnorm"][g_idx];
        let b = cfg.grp * RGRP_STRIDE;
        let mr = cfg.m_row;
        let zr = z_tr.squeeze_ext10_vec(b"rmsdn_zr", mr, true);
        let dn_ev = eval_init(3, b + RGRP_DIFF_NORM, &zr, &mut init_evs);
        let act_vec: Vec<Ext10> = (0..(1usize << mr))
            .map(|row| {
                let active = match g_idx {
                    0 => {
                        let sl = row >> 4;
                        sl < 25 || (32..56).contains(&sl)
                    }
                    1 => (row >> 8) < 54,
                    _ => (row & 15) < 10 && (row >> 8) < 6,
                };
                if active {
                    Ext10::ONE
                } else {
                    Ext10::ZERO
                }
            })
            .collect();
        let diff_p4: Vec<Ext10> = (0..(1usize << mr))
            .map(|row| {
                Ext10::from_bb(bsub(
                    bsub(m3[b + RGRP_POW4][row], 1),
                    m3[b + RGRP_RNORM][row],
                ))
            })
            .collect();
        enqueue_wit_pub(
            spec,
            vec![(3, b + RGRP_DIFF_NORM, zr.clone(), dn_ev)],
            3,
            999,
            Some(diff_p4),
            None,
            act_vec,
            zr,
            Some(Box::new(move |chr, wr, tc| {
                tc.online_claims[3].push(JointLinearClaimExt10 {
                    terms: vec![
                        LinearTermExt10::PointEval {
                            subtable: b + RGRP_POW4,
                            point: chr.to_vec(),
                            weight: Ext10::ONE,
                        },
                        LinearTermExt10::PointEval {
                            subtable: b + RGRP_RNORM,
                            point: chr.to_vec(),
                            weight: Ext10::ONE.neg(),
                        },
                    ],
                    rhs: wr.add(Ext10::ONE),
                });
            })),
        );
    }

    // Step E: `29` `sec_sec_proofs`:
    // 1. `ss_gdn_gamma_rec`:
    {
        let z17 = z_tr.squeeze_ext10_vec(b"gmrec_z", 17, true);
        let gm_ev0 = eval_init(0, M0_GAMMA, &z17, &mut init_evs);
        let rgm_ev0 = eval_init(0, M0_REM_GAMMA, &z17, &mut init_evs);
        let mut g_prev = vec![Ext10::ZERO; 1 << 17];
        let mut a_lift = vec![Ext10::ZERO; 1 << 17];
        for g in 0..GDN_PAD {
            for j in 0..16 {
                for i in 0..16 {
                    for h in 0..16 {
                        let idx = h + (i << 4) + (j << 8) + (g << 12);
                        a_lift[idx] = Ext10::from_bb(m0[M0_ALPHA_Q12][h + (i << 4) + (g << 8)]);
                        if i > j {
                            g_prev[idx] = Ext10::from_bb(
                                m0[M0_GAMMA][h + ((i - 1) << 4) + (j << 8) + (g << 12)],
                            );
                        }
                    }
                }
            }
        }
        ein_inputs.push(EinSumProverInput {
            left_tab: g_prev,
            right_tab: a_lift,
            mu_s: 17,
            kappa: 0,
            z_s: z17.clone(),
            spec_name: "ss_gdn_gamma_rec".to_string(),
        });
        ein_finishes.push(Box::new(move |sol, tc| {
            tc.online_claims[0].push(JointLinearClaimExt10::point_eval(
                M0_GAMMA,
                z17.clone(),
                gm_ev0,
            ));
            tc.online_claims[0].push(JointLinearClaimExt10::point_eval(
                M0_REM_GAMMA,
                z17.clone(),
                rgm_ev0,
            ));
            let SolvedEinSumExt10 {
                prf,
                rho,
                challenges: ch,
                left_at_r: gp_at_r,
                term,
                ..
            } = sol;
            let eq_i = build_eq_table_lsb_ext10(&ch[4..8]);
            let eq_j = build_eq_table_lsb_ext10(&ch[8..12]);
            let mut terms_gp = Vec::with_capacity(120);
            for (j, &eq_j_val) in eq_j.iter().enumerate() {
                for ip in j..15 {
                    terms_gp.push(LinearTermExt10::PointEval {
                        subtable: M0_GAMMA,
                        point: concat_pts(&[
                            &ch[..4],
                            &bits_to_ext10(ip, 4),
                            &bits_to_ext10(j, 4),
                            &ch[12..17],
                        ]),
                        weight: eq_i[ip + 1].mul(eq_j_val),
                    });
                }
            }
            tc.online_claims[0].push(JointLinearClaimExt10 {
                terms: terms_gp,
                rhs: gp_at_r,
            });
            let al_ev = tc.push_term_eval(
                &mats_all,
                0,
                M0_ALPHA_Q12,
                concat_pts(&[&ch[..8], &ch[12..17]]),
            );
            let (w_sum, w_at) =
                GMaskExt10::build_spec_weights(gm_specs_ref, "ss_gdn_gamma_rec", &ch);
            tc.online_claims[2].push(JointLinearClaimExt10::gmask_sum_claim(
                gm_limb_ids,
                &w_sum,
                prf.gmask_sum,
            ));
            tc.online_claims[2].push(JointLinearClaimExt10::hvzk_terminal_weld(
                Vec::new(),
                gm_limb_ids,
                &w_at,
                rho,
                term.sub(eq_mle_ext10(&z17, &ch).mul(gp_at_r).mul(al_ev)),
            ));
            tc.sec_sec_proofs.push(SecSecEinSumOpening {
                prf,
                left_at_r: gp_at_r,
            });
        }));
    }

    // 2. `ss_gdn_dkk`:
    {
        let z_h = z_tr.squeeze_ext10_vec(b"dkk_zh", 4, true);
        let z_i = z_tr.squeeze_ext10_vec(b"dkk_zi", 4, true);
        let z_j = z_tr.squeeze_ext10_vec(b"dkk_zj", 4, true);
        let z_g = z_tr.squeeze_ext10_vec(b"dkk_zg", 5, true);
        let pt17 = concat_pts(&[&z_h, &z_i, &z_j, &z_g]);
        let dkk_ev = eval_init(0, M0_DKK, &pt17, &mut init_evs);
        let rdkk_ev = eval_init(0, M0_REM_DKK, &pt17, &mut init_evs);

        let eq_i = build_eq_table_lsb_ext10(&z_i);
        let eq_j = build_eq_table_lsb_ext10(&z_j);
        let mut kn_i = vec![Ext10::ZERO; 512 * 128];
        let mut kn_j = vec![Ext10::ZERO; 512 * 128];
        let b1 = RGRP_STRIDE;
        for g in 0..NUM_GDN_LAYERS {
            let gk = 3 * g + 1;
            for h in 0..16 {
                let hg = h + (g << 4);
                for t in 0..16 {
                    let base = (h + (t << 4) + (gk << 8)) << 7;
                    let sl = &m3[b1 + RGRP_YOUT][base..base + 128];
                    for d in 0..128 {
                        kn_i[hg + (d << 9)] = kn_i[hg + (d << 9)].add(eq_i[t].scale_bb(sl[d]));
                        kn_j[hg + (d << 9)] = kn_j[hg + (d << 9)].add(eq_j[t].scale_bb(sl[d]));
                    }
                }
            }
        }
        let z_hg = concat_pts(&[&z_h, &z_g]);
        ein_inputs.push(EinSumProverInput {
            left_tab: kn_i,
            right_tab: kn_j,
            mu_s: 9,
            kappa: 7,
            z_s: z_hg.clone(),
            spec_name: "ss_gdn_dkk".to_string(),
        });
        let m3_ref = &m3;
        ein_finishes.push(Box::new(move |sol, tc| {
            tc.online_claims[0].push(JointLinearClaimExt10::point_eval(
                M0_DKK,
                pt17.clone(),
                dkk_ev,
            ));
            tc.online_claims[0].push(JointLinearClaimExt10::point_eval(M0_REM_DKK, pt17, rdkk_ev));
            let SolvedEinSumExt10 {
                prf,
                rho,
                challenges: ch,
                left_at_r: l_r,
                term,
                ..
            } = sol;
            let (r_h, r_g, r_d) = (&ch[..4], &ch[4..9], &ch[9..16]);
            let eq_rg = build_eq_table_lsb_ext10(r_g);
            let mut t_i = Vec::with_capacity(18);
            let mut t_j = Vec::with_capacity(18);
            let mut r_val = Ext10::ZERO;
            for (g, &eq_rg_g) in eq_rg[..NUM_GDN_LAYERS].iter().enumerate() {
                let gk_bits = bits_to_ext10(3 * g + 1, 6);
                let pti = concat_pts(&[r_d, r_h, &z_i, &gk_bits]);
                let ptj = concat_pts(&[r_d, r_h, &z_j, &gk_bits]);
                r_val = r_val.add(eq_rg_g.mul(mle_eval_bb_at_ext10(&m3_ref[b1 + RGRP_YOUT], &ptj)));
                t_i.push(LinearTermExt10::PointEval {
                    subtable: b1 + RGRP_YOUT,
                    point: pti,
                    weight: eq_rg_g,
                });
                t_j.push(LinearTermExt10::PointEval {
                    subtable: b1 + RGRP_YOUT,
                    point: ptj,
                    weight: eq_rg_g,
                });
            }
            tc.term_evs.push(r_val);
            tc.online_claims[3].push(JointLinearClaimExt10 {
                terms: t_i,
                rhs: l_r,
            });
            tc.online_claims[3].push(JointLinearClaimExt10 {
                terms: t_j,
                rhs: r_val,
            });
            let (w_sum, w_at) = GMaskExt10::build_spec_weights(gm_specs_ref, "ss_gdn_dkk", &ch);
            tc.online_claims[2].push(JointLinearClaimExt10::gmask_sum_claim(
                gm_limb_ids,
                &w_sum,
                prf.gmask_sum,
            ));
            tc.online_claims[2].push(JointLinearClaimExt10::hvzk_terminal_weld(
                Vec::new(),
                gm_limb_ids,
                &w_at,
                rho,
                term.sub(eq_mle_ext10(&z_hg, &ch[..9]).mul(l_r).mul(r_val)),
            ));
            tc.sec_sec_proofs.push(SecSecEinSumOpening {
                prf,
                left_at_r: l_r,
            });
        }));
    }

    // 3. `ss_gdn_bg`:
    {
        let z17 = z_tr.squeeze_ext10_vec(b"bg_z", 17, true);
        let bg_ev0 = eval_init(0, M0_BG, &z17, &mut init_evs);
        let rbg_ev0 = eval_init(0, M0_REM_BG, &z17, &mut init_evs);
        let b_lift: Vec<Ext10> = (0..(1 << 17))
            .map(|idx| {
                let h = idx & 15;
                let i = (idx >> 4) & 15;
                let g = idx >> 12;
                Ext10::from_bb(m0[M0_BETA_Q10][h + (i << 4) + (g << 8)])
            })
            .collect();
        let gm_ext: Vec<Ext10> = m0[M0_GAMMA]
            .par_iter()
            .map(|&v| Ext10::from_bb(v))
            .collect();
        ein_inputs.push(EinSumProverInput {
            left_tab: b_lift,
            right_tab: gm_ext,
            mu_s: 17,
            kappa: 0,
            z_s: z17.clone(),
            spec_name: "ss_gdn_bg".to_string(),
        });
        ein_finishes.push(Box::new(move |sol, tc| {
            tc.online_claims[0].push(JointLinearClaimExt10::point_eval(
                M0_BG,
                z17.clone(),
                bg_ev0,
            ));
            tc.online_claims[0].push(JointLinearClaimExt10::point_eval(
                M0_REM_BG,
                z17.clone(),
                rbg_ev0,
            ));
            let SolvedEinSumExt10 {
                prf,
                rho,
                challenges: ch,
                left_at_r: l_r,
                term,
                ..
            } = sol;
            let _ = tc.push_term_eval(
                &mats_all,
                0,
                M0_BETA_Q10,
                concat_pts(&[&ch[..8], &ch[12..17]]),
            );
            let gm_ev = tc.push_term_eval(&mats_all, 0, M0_GAMMA, ch.clone());
            let (w_sum, w_at) = GMaskExt10::build_spec_weights(gm_specs_ref, "ss_gdn_bg", &ch);
            tc.online_claims[2].push(JointLinearClaimExt10::gmask_sum_claim(
                gm_limb_ids,
                &w_sum,
                prf.gmask_sum,
            ));
            tc.online_claims[2].push(JointLinearClaimExt10::hvzk_terminal_weld(
                Vec::new(),
                gm_limb_ids,
                &w_at,
                rho,
                term.sub(eq_mle_ext10(&z17, &ch).mul(l_r).mul(gm_ev)),
            ));
            tc.sec_sec_proofs.push(SecSecEinSumOpening {
                prf,
                left_at_r: l_r,
            });
        }));
    }

    // 4. `ss_gdn_lwy`:
    {
        let z17 = z_tr.squeeze_ext10_vec(b"lwy_z", 17, true);
        let lwy_ev = eval_init(0, M0_L_WY, &z17, &mut init_evs);
        let rlwy_ev = eval_init(0, M0_REM_LWY, &z17, &mut init_evs);
        let dkk_gt: Vec<Ext10> = (0..(1 << 17))
            .map(|idx| {
                let i = (idx >> 4) & 15;
                let j = (idx >> 8) & 15;
                if i > j {
                    Ext10::from_bb(m0[M0_DKK][idx])
                } else {
                    Ext10::ZERO
                }
            })
            .collect();
        let bg_ext: Vec<Ext10> = m0[M0_BG].par_iter().map(|&v| Ext10::from_bb(v)).collect();
        ein_inputs.push(EinSumProverInput {
            left_tab: dkk_gt,
            right_tab: bg_ext,
            mu_s: 17,
            kappa: 0,
            z_s: z17.clone(),
            spec_name: "ss_gdn_lwy".to_string(),
        });
        ein_finishes.push(Box::new(move |sol, tc| {
            tc.online_claims[0].push(JointLinearClaimExt10::point_eval(
                M0_L_WY,
                z17.clone(),
                lwy_ev,
            ));
            tc.online_claims[0].push(JointLinearClaimExt10::point_eval(
                M0_REM_LWY,
                z17.clone(),
                rlwy_ev,
            ));
            let SolvedEinSumExt10 {
                prf,
                rho,
                challenges: ch,
                left_at_r: l_r,
                term,
                ..
            } = sol;
            let eq_i = build_eq_table_lsb_ext10(&ch[4..8]);
            let eq_j = build_eq_table_lsb_ext10(&ch[8..12]);
            let mut dkk_terms = Vec::with_capacity(120);
            for (j, &eq_j_val) in eq_j.iter().enumerate() {
                for (i, &eq_i_val) in eq_i.iter().enumerate().skip(j + 1) {
                    dkk_terms.push(LinearTermExt10::PointEval {
                        subtable: M0_DKK,
                        point: concat_pts(&[
                            &ch[..4],
                            &bits_to_ext10(i, 4),
                            &bits_to_ext10(j, 4),
                            &ch[12..17],
                        ]),
                        weight: eq_i_val.mul(eq_j_val),
                    });
                }
            }
            tc.online_claims[0].push(JointLinearClaimExt10 {
                terms: dkk_terms,
                rhs: l_r,
            });
            let bg_ev = tc.push_term_eval(&mats_all, 0, M0_BG, ch.clone());
            let (w_sum, w_at) = GMaskExt10::build_spec_weights(gm_specs_ref, "ss_gdn_lwy", &ch);
            tc.online_claims[2].push(JointLinearClaimExt10::gmask_sum_claim(
                gm_limb_ids,
                &w_sum,
                prf.gmask_sum,
            ));
            tc.online_claims[2].push(JointLinearClaimExt10::hvzk_terminal_weld(
                Vec::new(),
                gm_limb_ids,
                &w_at,
                rho,
                term.sub(eq_mle_ext10(&z17, &ch).mul(l_r).mul(bg_ev)),
            ));
            tc.sec_sec_proofs.push(SecSecEinSumOpening {
                prf,
                left_at_r: l_r,
            });
        }));
    }

    // 5. `ss_gdn_dqk`:
    {
        let z_h = z_tr.squeeze_ext10_vec(b"dqk_zh", 4, true);
        let z_i = z_tr.squeeze_ext10_vec(b"dqk_zi", 4, true);
        let z_j = z_tr.squeeze_ext10_vec(b"dqk_zj", 4, true);
        let z_g = z_tr.squeeze_ext10_vec(b"dqk_zg", 5, true);
        let pt17 = concat_pts(&[&z_h, &z_i, &z_j, &z_g]);
        let dqk_ev = eval_init(0, M0_DQK, &pt17, &mut init_evs);
        let rdqk_ev = eval_init(0, M0_REM_DQK, &pt17, &mut init_evs);

        let eq_i = build_eq_table_lsb_ext10(&z_i);
        let eq_j = build_eq_table_lsb_ext10(&z_j);
        let mut qn_i = vec![Ext10::ZERO; 512 * 128];
        let mut kn_j = vec![Ext10::ZERO; 512 * 128];
        let b1 = RGRP_STRIDE;
        for g in 0..NUM_GDN_LAYERS {
            for h in 0..16 {
                let hg = h + (g << 4);
                for t in 0..16 {
                    let bq = (h + (t << 4) + ((3 * g) << 8)) << 7;
                    let bk = (h + (t << 4) + ((3 * g + 1) << 8)) << 7;
                    for d in 0..128 {
                        qn_i[hg + (d << 9)] =
                            qn_i[hg + (d << 9)].add(eq_i[t].scale_bb(m3[b1 + RGRP_YOUT][bq + d]));
                        kn_j[hg + (d << 9)] =
                            kn_j[hg + (d << 9)].add(eq_j[t].scale_bb(m3[b1 + RGRP_YOUT][bk + d]));
                    }
                }
            }
        }
        let z_hg = concat_pts(&[&z_h, &z_g]);
        ein_inputs.push(EinSumProverInput {
            left_tab: qn_i,
            right_tab: kn_j,
            mu_s: 9,
            kappa: 7,
            z_s: z_hg.clone(),
            spec_name: "ss_gdn_dqk".to_string(),
        });
        let m3_ref = &m3;
        ein_finishes.push(Box::new(move |sol, tc| {
            tc.online_claims[0].push(JointLinearClaimExt10::point_eval(
                M0_DQK,
                pt17.clone(),
                dqk_ev,
            ));
            tc.online_claims[0].push(JointLinearClaimExt10::point_eval(M0_REM_DQK, pt17, rdqk_ev));
            let SolvedEinSumExt10 {
                prf,
                rho,
                challenges: ch,
                left_at_r: l_r,
                term,
                ..
            } = sol;
            let (r_h, r_g, r_d) = (&ch[..4], &ch[4..9], &ch[9..16]);
            let eq_rg = build_eq_table_lsb_ext10(r_g);
            let mut t_i = Vec::with_capacity(18);
            let mut t_j = Vec::with_capacity(18);
            let mut r_val = Ext10::ZERO;
            for (g, &eq_rg_g) in eq_rg[..NUM_GDN_LAYERS].iter().enumerate() {
                let pti = concat_pts(&[r_d, r_h, &z_i, &bits_to_ext10(3 * g, 6)]);
                let ptj = concat_pts(&[r_d, r_h, &z_j, &bits_to_ext10(3 * g + 1, 6)]);
                r_val = r_val.add(eq_rg_g.mul(mle_eval_bb_at_ext10(&m3_ref[b1 + RGRP_YOUT], &ptj)));
                t_i.push(LinearTermExt10::PointEval {
                    subtable: b1 + RGRP_YOUT,
                    point: pti,
                    weight: eq_rg_g,
                });
                t_j.push(LinearTermExt10::PointEval {
                    subtable: b1 + RGRP_YOUT,
                    point: ptj,
                    weight: eq_rg_g,
                });
            }
            tc.term_evs.push(r_val);
            tc.online_claims[3].push(JointLinearClaimExt10 {
                terms: t_i,
                rhs: l_r,
            });
            tc.online_claims[3].push(JointLinearClaimExt10 {
                terms: t_j,
                rhs: r_val,
            });
            let (w_sum, w_at) = GMaskExt10::build_spec_weights(gm_specs_ref, "ss_gdn_dqk", &ch);
            tc.online_claims[2].push(JointLinearClaimExt10::gmask_sum_claim(
                gm_limb_ids,
                &w_sum,
                prf.gmask_sum,
            ));
            tc.online_claims[2].push(JointLinearClaimExt10::hvzk_terminal_weld(
                Vec::new(),
                gm_limb_ids,
                &w_at,
                rho,
                term.sub(eq_mle_ext10(&z_hg, &ch[..9]).mul(l_r).mul(r_val)),
            ));
            tc.sec_sec_proofs.push(SecSecEinSumOpening {
                prf,
                left_at_r: l_r,
            });
        }));
    }

    // 6. `ss_gdn_awy`:
    {
        let z17 = z_tr.squeeze_ext10_vec(b"awy_z", 17, true);
        let awy_ev = eval_init(0, M0_A_WY, &z17, &mut init_evs);
        let rawy_ev = eval_init(0, M0_REM_AWY, &z17, &mut init_evs);
        let dqk_ext: Vec<Ext10> = m0[M0_DQK].par_iter().map(|&v| Ext10::from_bb(v)).collect();
        let gm_ext: Vec<Ext10> = m0[M0_GAMMA]
            .par_iter()
            .map(|&v| Ext10::from_bb(v))
            .collect();
        ein_inputs.push(EinSumProverInput {
            left_tab: dqk_ext,
            right_tab: gm_ext,
            mu_s: 17,
            kappa: 0,
            z_s: z17.clone(),
            spec_name: "ss_gdn_awy".to_string(),
        });
        ein_finishes.push(Box::new(move |sol, tc| {
            tc.online_claims[0].push(JointLinearClaimExt10::point_eval(
                M0_A_WY,
                z17.clone(),
                awy_ev,
            ));
            tc.online_claims[0].push(JointLinearClaimExt10::point_eval(
                M0_REM_AWY,
                z17.clone(),
                rawy_ev,
            ));
            let SolvedEinSumExt10 {
                prf,
                rho,
                challenges: ch,
                left_at_r: l_r,
                term,
                ..
            } = sol;
            let _ = tc.push_term_eval(&mats_all, 0, M0_DQK, ch.clone());
            let gm_ev = tc.push_term_eval(&mats_all, 0, M0_GAMMA, ch.clone());
            let (w_sum, w_at) = GMaskExt10::build_spec_weights(gm_specs_ref, "ss_gdn_awy", &ch);
            tc.online_claims[2].push(JointLinearClaimExt10::gmask_sum_claim(
                gm_limb_ids,
                &w_sum,
                prf.gmask_sum,
            ));
            tc.online_claims[2].push(JointLinearClaimExt10::hvzk_terminal_weld(
                Vec::new(),
                gm_limb_ids,
                &w_at,
                rho,
                term.sub(eq_mle_ext10(&z17, &ch).mul(l_r).mul(gm_ev)),
            ));
            tc.sec_sec_proofs.push(SecSecEinSumOpening {
                prf,
                left_at_r: l_r,
            });
        }));
    }

    // 7. `ss_gdn_vbeta`:
    {
        let z20 = z_tr.squeeze_ext10_vec(b"vb_z", 20, true);
        let vb_ev = eval_init(0, M0_V_BETA, &z20, &mut init_evs);
        let rvb_ev = eval_init(0, M0_REM_VBETA, &z20, &mut init_evs);
        let b_lift: Vec<Ext10> = (0..(1 << 20))
            .map(|idx| {
                let h = (idx >> 7) & 15;
                let t = (idx >> 11) & 15;
                let g = idx >> 15;
                if g < 18 {
                    Ext10::from_bb(m0[M0_BETA_Q10][h + (t << 4) + (g << 8)])
                } else {
                    Ext10::ZERO
                }
            })
            .collect();
        let vr_ext: Vec<Ext10> = (0..(1 << 20))
            .map(|idx| Ext10::from_bb(m0[M0_CONV_SILU][(idx & 2047) + 4096 + ((idx >> 11) << 13)]))
            .collect();
        ein_inputs.push(EinSumProverInput {
            left_tab: b_lift,
            right_tab: vr_ext,
            mu_s: 20,
            kappa: 0,
            z_s: z20.clone(),
            spec_name: "ss_gdn_vbeta".to_string(),
        });
        ein_finishes.push(Box::new(move |sol, tc| {
            tc.online_claims[0].push(JointLinearClaimExt10::point_eval(
                M0_V_BETA,
                z20.clone(),
                vb_ev,
            ));
            tc.online_claims[0].push(JointLinearClaimExt10::point_eval(
                M0_REM_VBETA,
                z20.clone(),
                rvb_ev,
            ));
            let SolvedEinSumExt10 {
                prf,
                rho,
                challenges: ch,
                left_at_r: l_r,
                term,
                ..
            } = sol;
            let eq_rg = build_eq_table_lsb_ext10(&ch[15..20]);
            let b_terms: Vec<LinearTermExt10> = (0..NUM_GDN_LAYERS)
                .map(|g| LinearTermExt10::PointEval {
                    subtable: M0_BETA_Q10,
                    point: concat_pts(&[&ch[7..15], &bits_to_ext10(g, 5)]),
                    weight: eq_rg[g],
                })
                .collect();
            tc.online_claims[0].push(JointLinearClaimExt10 {
                terms: b_terms,
                rhs: l_r,
            });
            let vr_pt = concat_pts(&[&ch[..11], &[Ext10::ZERO, Ext10::ONE], &ch[11..20]]);
            let vr_ev = tc.push_term_eval(&mats_all, 0, M0_CONV_SILU, vr_pt);
            let (w_sum, w_at) = GMaskExt10::build_spec_weights(gm_specs_ref, "ss_gdn_vbeta", &ch);
            tc.online_claims[2].push(JointLinearClaimExt10::gmask_sum_claim(
                gm_limb_ids,
                &w_sum,
                prf.gmask_sum,
            ));
            tc.online_claims[2].push(JointLinearClaimExt10::hvzk_terminal_weld(
                Vec::new(),
                gm_limb_ids,
                &w_at,
                rho,
                term.sub(eq_mle_ext10(&z20, &ch).mul(l_r).mul(vr_ev)),
            ));
            tc.sec_sec_proofs.push(SecSecEinSumOpening {
                prf,
                left_at_r: l_r,
            });
        }));
    }

    // 8 & 9: `ss_gdn_uwy_solve` & `ss_gdn_ywy_read`:
    for (spec, mat_st, out_st, rem_st, is_solve) in [
        ("ss_gdn_uwy_solve", M0_L_WY, M0_U_WY, M0_REM_UWY, true),
        ("ss_gdn_ywy_read", M0_A_WY, M0_Y_WY, M0_REM_YWY, false),
    ] {
        let z_d = z_tr.squeeze_ext10_vec(b"wy_zd", 7, true);
        let z_h = z_tr.squeeze_ext10_vec(b"wy_zh", 4, true);
        let z_i = z_tr.squeeze_ext10_vec(b"wy_zi", 4, true);
        let z_g = z_tr.squeeze_ext10_vec(b"wy_zg", 5, true);
        let pt20 = concat_pts(&[&z_d, &z_h, &z_i, &z_g]);
        let opt_vb = if is_solve {
            Some(eval_init(0, M0_V_BETA, &pt20, &mut init_evs))
        } else {
            None
        };
        let o_ev = eval_init(0, out_st, &pt20, &mut init_evs);
        let r_ev = eval_init(0, rem_st, &pt20, &mut init_evs);

        let eq_i = build_eq_table_lsb_ext10(&z_i);
        let eq_d = build_eq_table_lsb_ext10(&z_d);
        let mut left_hgj = vec![Ext10::ZERO; 512 * 16];
        let mut right_hgj = vec![Ext10::ZERO; 512 * 16];
        for g in 0..32 {
            for h in 0..16 {
                let hg = h + (g << 4);
                for j in 0..16 {
                    let mut sl = Ext10::ZERO;
                    for i in 0..16 {
                        sl = sl
                            .add(eq_i[i].scale_bb(m0[mat_st][h + (i << 4) + (j << 8) + (g << 12)]));
                    }
                    left_hgj[hg + (j << 9)] = sl;
                    let mut sr = Ext10::ZERO;
                    let u_base = (h << 7) + (j << 11) + (g << 15);
                    for d in 0..128 {
                        sr = sr.add(eq_d[d].scale_bb(m0[M0_U_WY][u_base + d]));
                    }
                    right_hgj[hg + (j << 9)] = sr;
                }
            }
        }
        let z_hg = concat_pts(&[&z_h, &z_g]);
        ein_inputs.push(EinSumProverInput {
            left_tab: left_hgj,
            right_tab: right_hgj,
            mu_s: 9,
            kappa: 4,
            z_s: z_hg.clone(),
            spec_name: spec.to_string(),
        });
        ein_finishes.push(Box::new(move |sol, tc| {
            if let Some(vbe) = opt_vb {
                tc.online_claims[0].push(JointLinearClaimExt10::point_eval(
                    M0_V_BETA,
                    pt20.clone(),
                    vbe,
                ));
            }
            tc.online_claims[0].push(JointLinearClaimExt10::point_eval(
                out_st,
                pt20.clone(),
                o_ev,
            ));
            tc.online_claims[0].push(JointLinearClaimExt10::point_eval(rem_st, pt20, r_ev));
            let SolvedEinSumExt10 {
                prf,
                rho,
                challenges: ch,
                left_at_r: l_r,
                term,
                ..
            } = sol;
            let (r_h, r_g, r_j) = (&ch[..4], &ch[4..9], &ch[9..13]);
            tc.online_claims[0].push(JointLinearClaimExt10::point_eval(
                mat_st,
                concat_pts(&[r_h, &z_i, r_j, r_g]),
                l_r,
            ));
            let u_ev = tc.push_term_eval(&mats_all, 0, M0_U_WY, concat_pts(&[&z_d, r_h, r_j, r_g]));
            let (w_sum, w_at) = GMaskExt10::build_spec_weights(gm_specs_ref, spec, &ch);
            tc.online_claims[2].push(JointLinearClaimExt10::gmask_sum_claim(
                gm_limb_ids,
                &w_sum,
                prf.gmask_sum,
            ));
            tc.online_claims[2].push(JointLinearClaimExt10::hvzk_terminal_weld(
                Vec::new(),
                gm_limb_ids,
                &w_at,
                rho,
                term.sub(eq_mle_ext10(&z_hg, &ch[..9]).mul(l_r).mul(u_ev)),
            ));
            tc.sec_sec_proofs.push(SecSecEinSumOpening {
                prf,
                left_at_r: l_r,
            });
        }));
    }

    // 10. `ss_gdn_gated`:
    {
        let z20 = z_tr.squeeze_ext10_vec(b"gg_z", 20, true);
        let gt_ev = eval_init(0, M0_GATED, &z20, &mut init_evs);
        let rgt_ev = eval_init(0, M0_REM_GATED, &z20, &mut init_evs);
        let b1 = RGRP_STRIDE;
        let yn_20: Vec<Ext10> = (0..(1 << 20))
            .map(|idx| {
                let g = idx >> 15;
                if g < 18 {
                    Ext10::from_bb(m3[b1 + RGRP_YOUT][(idx & 0x7FFF) + ((3 * g + 2) << 15)])
                } else {
                    Ext10::ZERO
                }
            })
            .collect();
        let zs_20: Vec<Ext10> = m0[M0_Z_SILU]
            .par_iter()
            .map(|&v| Ext10::from_bb(v))
            .collect();
        ein_inputs.push(EinSumProverInput {
            left_tab: yn_20,
            right_tab: zs_20,
            mu_s: 20,
            kappa: 0,
            z_s: z20.clone(),
            spec_name: "ss_gdn_gated".to_string(),
        });
        ein_finishes.push(Box::new(move |sol, tc| {
            tc.online_claims[0].push(JointLinearClaimExt10::point_eval(
                M0_GATED,
                z20.clone(),
                gt_ev,
            ));
            tc.online_claims[0].push(JointLinearClaimExt10::point_eval(
                M0_REM_GATED,
                z20.clone(),
                rgt_ev,
            ));
            let SolvedEinSumExt10 {
                prf,
                rho,
                challenges: ch,
                left_at_r: l_r,
                term,
                ..
            } = sol;
            let eq_rg = build_eq_table_lsb_ext10(&ch[15..20]);
            let mut yn_terms = Vec::with_capacity(18);
            for (g, &eq_rg_g) in eq_rg[..NUM_GDN_LAYERS].iter().enumerate() {
                yn_terms.push(LinearTermExt10::PointEval {
                    subtable: b1 + RGRP_YOUT,
                    point: concat_pts(&[&ch[..15], &bits_to_ext10(3 * g + 2, 6)]),
                    weight: eq_rg_g,
                });
            }
            tc.online_claims[3].push(JointLinearClaimExt10 {
                terms: yn_terms,
                rhs: l_r,
            });
            let zs_ev = tc.push_term_eval(&mats_all, 0, M0_Z_SILU, ch.clone());
            let (w_sum, w_at) = GMaskExt10::build_spec_weights(gm_specs_ref, "ss_gdn_gated", &ch);
            tc.online_claims[2].push(JointLinearClaimExt10::gmask_sum_claim(
                gm_limb_ids,
                &w_sum,
                prf.gmask_sum,
            ));
            tc.online_claims[2].push(JointLinearClaimExt10::hvzk_terminal_weld(
                Vec::new(),
                gm_limb_ids,
                &w_at,
                rho,
                term.sub(eq_mle_ext10(&z20, &ch).mul(l_r).mul(zs_ev)),
            ));
            tc.sec_sec_proofs.push(SecSecEinSumOpening {
                prf,
                left_at_r: l_r,
            });
        }));
    }

    // 11. `ss_gqa_qk`:
    {
        let z_tj = z_tr.squeeze_ext10_vec(b"qk_ztj", 4, true);
        let z_ti = z_tr.squeeze_ext10_vec(b"qk_zti", 4, true);
        let z_hq = z_tr.squeeze_ext10_vec(b"qk_zhq", 3, true);
        let z_q = z_tr.squeeze_ext10_vec(b"qk_zq", 3, true);
        let pt14 = concat_pts(&[&z_tj, &z_ti, &z_hq, &z_q]);
        let sc_ev = eval_init(1, M1_SC_Q8, &pt14, &mut init_evs);
        let rsc_ev = eval_init(1, M1_REM_SC, &pt14, &mut init_evs);

        let eq_tj = build_eq_table_lsb_ext10(&z_tj);
        let mut k_caus = vec![Ext10::ZERO; 1024 * 256];
        let mut q_unf = vec![Ext10::ZERO; 1024 * 256];
        for q in 0..GQA_PAD {
            for hq in 0..GQA_HQ {
                let hk = hq >> 2;
                for ti in 0..16 {
                    let row10 = ti + (hq << 4) + (q << 7);
                    let q_base = (hq << 8) + (ti << 11) + (q << 15);
                    for dh in 0..256 {
                        q_unf[row10 + (dh << 10)] = Ext10::from_bb(m1[M1_QH_R][q_base + dh]);
                    }
                    if q < NUM_GQA_LAYERS {
                        for (tj, &ew) in eq_tj[..=ti].iter().enumerate() {
                            let k_base = (hk << 8) + (tj << 9) + (q << 13);
                            for dh in 0..256 {
                                k_caus[row10 + (dh << 10)] = k_caus[row10 + (dh << 10)]
                                    .add(ew.scale_bb(m1[M1_KH_R][k_base + dh]));
                            }
                        }
                    }
                }
            }
        }
        let z10 = concat_pts(&[&z_ti, &z_hq, &z_q]);
        ein_inputs.push(EinSumProverInput {
            left_tab: k_caus,
            right_tab: q_unf,
            mu_s: 10,
            kappa: 8,
            z_s: z10.clone(),
            spec_name: "ss_gqa_qk".to_string(),
        });
        ein_finishes.push(Box::new(move |sol, tc| {
            tc.online_claims[1].push(JointLinearClaimExt10::point_eval(
                M1_SC_Q8,
                pt14.clone(),
                sc_ev,
            ));
            tc.online_claims[1].push(JointLinearClaimExt10::point_eval(M1_REM_SC, pt14, rsc_ev));
            let SolvedEinSumExt10 {
                prf,
                rho,
                challenges: ch,
                left_at_r: l_r,
                term,
                ..
            } = sol;
            let (r_ti, r_hq, r_q, r_dh) = (&ch[..4], &ch[4..7], &ch[7..10], &ch[10..18]);
            let eq_rti = build_eq_table_lsb_ext10(r_ti);
            let eq_rq = build_eq_table_lsb_ext10(r_q);
            let mut k_terms = Vec::with_capacity(96);
            for (q, &eq_rq_q) in eq_rq[..NUM_GQA_LAYERS].iter().enumerate() {
                let q_bits = bits_to_ext10(q, 3);
                for tj in 0..16 {
                    let mut sum_ti = Ext10::ZERO;
                    for &eti in &eq_rti[tj..16] {
                        sum_ti = sum_ti.add(eti);
                    }
                    k_terms.push(LinearTermExt10::PointEval {
                        subtable: M1_KH_R,
                        point: concat_pts(&[r_dh, &[r_hq[2]], &bits_to_ext10(tj, 4), &q_bits]),
                        weight: eq_rq_q.mul(eq_tj[tj]).mul(sum_ti),
                    });
                }
            }
            tc.online_claims[1].push(JointLinearClaimExt10 {
                terms: k_terms,
                rhs: l_r,
            });
            let q_ev =
                tc.push_term_eval(&mats_all, 1, M1_QH_R, concat_pts(&[r_dh, r_hq, r_ti, r_q]));
            let (w_sum, w_at) = GMaskExt10::build_spec_weights(gm_specs_ref, "ss_gqa_qk", &ch);
            tc.online_claims[2].push(JointLinearClaimExt10::gmask_sum_claim(
                gm_limb_ids,
                &w_sum,
                prf.gmask_sum,
            ));
            tc.online_claims[2].push(JointLinearClaimExt10::hvzk_terminal_weld(
                Vec::new(),
                gm_limb_ids,
                &w_at,
                rho,
                term.sub(eq_mle_ext10(&z10, &ch[..10]).mul(l_r).mul(q_ev)),
            ));
            tc.sec_sec_proofs.push(SecSecEinSumOpening {
                prf,
                left_at_r: l_r,
            });
        }));
    }

    // 12. `ss_gqa_sel_bool`:
    {
        let z14 = z_tr.squeeze_ext10_vec(b"selb_z", 14, true);
        let sel_ext: Vec<Ext10> = m1[M1_SEL_MAX].iter().map(|&v| Ext10::from_bb(v)).collect();
        let comp_ext: Vec<Ext10> = sel_ext.iter().map(|&v| Ext10::ONE.sub(v)).collect();
        ein_inputs.push(EinSumProverInput {
            left_tab: sel_ext,
            right_tab: comp_ext,
            mu_s: 14,
            kappa: 0,
            z_s: z14.clone(),
            spec_name: "ss_gqa_sel_bool".to_string(),
        });
        ein_finishes.push(Box::new(move |sol, tc| {
            let SolvedEinSumExt10 {
                prf,
                rho,
                challenges: ch,
                left_at_r: l_r,
                term,
                ..
            } = sol;
            tc.online_claims[1].push(JointLinearClaimExt10::point_eval(
                M1_SEL_MAX,
                ch.clone(),
                l_r,
            ));
            let (w_sum, w_at) =
                GMaskExt10::build_spec_weights(gm_specs_ref, "ss_gqa_sel_bool", &ch);
            tc.online_claims[2].push(JointLinearClaimExt10::gmask_sum_claim(
                gm_limb_ids,
                &w_sum,
                prf.gmask_sum,
            ));
            tc.online_claims[2].push(JointLinearClaimExt10::hvzk_terminal_weld(
                Vec::new(),
                gm_limb_ids,
                &w_at,
                rho,
                term.sub(eq_mle_ext10(&z14, &ch).mul(l_r).mul(Ext10::ONE.sub(l_r))),
            ));
            tc.sec_sec_proofs.push(SecSecEinSumOpening {
                prf,
                left_at_r: l_r,
            });
        }));
    }

    // 13. `ss_gqa_sel_max`:
    {
        let z14 = z_tr.squeeze_ext10_vec(b"selm_z", 14, true);
        let sel_ext: Vec<Ext10> = m1[M1_SEL_MAX].iter().map(|&v| Ext10::from_bb(v)).collect();
        let diff_ext: Vec<Ext10> = (0..(1 << 14))
            .map(|idx| Ext10::from_bb(bsub(m1[M1_M_MAX][idx >> 4], m1[M1_SC_Q8][idx])))
            .collect();
        ein_inputs.push(EinSumProverInput {
            left_tab: sel_ext,
            right_tab: diff_ext,
            mu_s: 14,
            kappa: 0,
            z_s: z14.clone(),
            spec_name: "ss_gqa_sel_max".to_string(),
        });
        ein_finishes.push(Box::new(move |sol, tc| {
            let SolvedEinSumExt10 {
                prf,
                rho,
                challenges: ch,
                left_at_r: l_r,
                term,
                ..
            } = sol;
            tc.online_claims[1].push(JointLinearClaimExt10::point_eval(
                M1_SEL_MAX,
                ch.clone(),
                l_r,
            ));
            let m_ev = tc.push_term_eval(&mats_all, 1, M1_M_MAX, ch[4..].to_vec());
            let sc_ev = tc.push_term_eval(&mats_all, 1, M1_SC_Q8, ch.clone());
            let (w_sum, w_at) = GMaskExt10::build_spec_weights(gm_specs_ref, "ss_gqa_sel_max", &ch);
            tc.online_claims[2].push(JointLinearClaimExt10::gmask_sum_claim(
                gm_limb_ids,
                &w_sum,
                prf.gmask_sum,
            ));
            tc.online_claims[2].push(JointLinearClaimExt10::hvzk_terminal_weld(
                Vec::new(),
                gm_limb_ids,
                &w_at,
                rho,
                term.sub(eq_mle_ext10(&z14, &ch).mul(l_r).mul(m_ev.sub(sc_ev))),
            ));
            tc.sec_sec_proofs.push(SecSecEinSumOpening {
                prf,
                left_at_r: l_r,
            });
        }));
    }

    // 14. `ss_gqa_psm_div`:
    {
        let z14 = z_tr.squeeze_ext10_vec(b"psmd_z", 14, true);
        let esm_ev = eval_init(1, M1_E_SM, &z14, &mut init_evs);
        let rpsm_ev = eval_init(1, M1_REM_PSM, &z14, &mut init_evs);
        let z_lift: Vec<Ext10> = (0..(1 << 14))
            .map(|idx| Ext10::from_bb(m1[M1_Z_SM][idx >> 4]))
            .collect();
        let p_ext: Vec<Ext10> = m1[M1_P_SM].iter().map(|&v| Ext10::from_bb(v)).collect();
        ein_inputs.push(EinSumProverInput {
            left_tab: z_lift,
            right_tab: p_ext,
            mu_s: 14,
            kappa: 0,
            z_s: z14.clone(),
            spec_name: "ss_gqa_psm_div".to_string(),
        });
        ein_finishes.push(Box::new(move |sol, tc| {
            tc.online_claims[1].push(JointLinearClaimExt10::point_eval(
                M1_E_SM,
                z14.clone(),
                esm_ev,
            ));
            tc.online_claims[1].push(JointLinearClaimExt10::point_eval(
                M1_REM_PSM,
                z14.clone(),
                rpsm_ev,
            ));
            let SolvedEinSumExt10 {
                prf,
                rho,
                challenges: ch,
                left_at_r: l_r,
                term,
                ..
            } = sol;
            tc.online_claims[1].push(JointLinearClaimExt10::point_eval(
                M1_Z_SM,
                ch[4..].to_vec(),
                l_r,
            ));
            let p_ev = tc.push_term_eval(&mats_all, 1, M1_P_SM, ch.clone());
            let (w_sum, w_at) = GMaskExt10::build_spec_weights(gm_specs_ref, "ss_gqa_psm_div", &ch);
            tc.online_claims[2].push(JointLinearClaimExt10::gmask_sum_claim(
                gm_limb_ids,
                &w_sum,
                prf.gmask_sum,
            ));
            tc.online_claims[2].push(JointLinearClaimExt10::hvzk_terminal_weld(
                Vec::new(),
                gm_limb_ids,
                &w_at,
                rho,
                term.sub(eq_mle_ext10(&z14, &ch).mul(l_r).mul(p_ev)),
            ));
            tc.sec_sec_proofs.push(SecSecEinSumOpening {
                prf,
                left_at_r: l_r,
            });
        }));
    }

    // 15. `ss_gqa_pv`:
    {
        let z_dh = z_tr.squeeze_ext10_vec(b"pv_zdh", 8, true);
        let z_hq = z_tr.squeeze_ext10_vec(b"pv_zhq", 3, true);
        let z_ti = z_tr.squeeze_ext10_vec(b"pv_zti", 4, true);
        let z_q = z_tr.squeeze_ext10_vec(b"pv_zq", 3, true);
        let pt18 = concat_pts(&[&z_dh, &z_hq, &z_ti, &z_q]);
        let aoh_ev = eval_init(1, M1_AO_H, &pt18, &mut init_evs);
        let raoh_ev = eval_init(1, M1_REM_AOH, &pt18, &mut init_evs);

        let eq_ti = build_eq_table_lsb_ext10(&z_ti);
        let eq_dh = build_eq_table_lsb_ext10(&z_dh);
        let mut p_fold = vec![Ext10::ZERO; 64 * 16];
        let mut v_fold = vec![Ext10::ZERO; 64 * 16];
        for q in 0..8 {
            for hq in 0..8 {
                let hk = hq >> 2;
                let hqq = hq + (q << 3);
                for tj in 0..16 {
                    let mut sp = Ext10::ZERO;
                    for ti in 0..16 {
                        sp = sp.add(
                            eq_ti[ti].scale_bb(m1[M1_P_SM][tj + (ti << 4) + (hq << 8) + (q << 11)]),
                        );
                    }
                    p_fold[hqq + (tj << 6)] = sp;
                    let mut sv = Ext10::ZERO;
                    let v_base = (hk << 8) + (tj << 9) + (q << 13);
                    for dh in 0..256 {
                        sv = sv.add(eq_dh[dh].scale_bb(m1[M1_V_PROJ][v_base + dh]));
                    }
                    v_fold[hqq + (tj << 6)] = sv;
                }
            }
        }
        let z6 = concat_pts(&[&z_hq, &z_q]);
        ein_inputs.push(EinSumProverInput {
            left_tab: p_fold,
            right_tab: v_fold,
            mu_s: 6,
            kappa: 4,
            z_s: z6.clone(),
            spec_name: "ss_gqa_pv".to_string(),
        });
        ein_finishes.push(Box::new(move |sol, tc| {
            tc.online_claims[1].push(JointLinearClaimExt10::point_eval(
                M1_AO_H,
                pt18.clone(),
                aoh_ev,
            ));
            tc.online_claims[1].push(JointLinearClaimExt10::point_eval(M1_REM_AOH, pt18, raoh_ev));
            let SolvedEinSumExt10 {
                prf,
                rho,
                challenges: ch,
                left_at_r: l_r,
                term,
                ..
            } = sol;
            let (r_hq, r_q, r_tj) = (&ch[..3], &ch[3..6], &ch[6..10]);
            tc.online_claims[1].push(JointLinearClaimExt10::point_eval(
                M1_P_SM,
                concat_pts(&[r_tj, &z_ti, r_hq, r_q]),
                l_r,
            ));
            let v_ev = tc.push_term_eval(
                &mats_all,
                1,
                M1_V_PROJ,
                concat_pts(&[&z_dh, &[r_hq[2]], r_tj, r_q]),
            );
            let (w_sum, w_at) = GMaskExt10::build_spec_weights(gm_specs_ref, "ss_gqa_pv", &ch);
            tc.online_claims[2].push(JointLinearClaimExt10::gmask_sum_claim(
                gm_limb_ids,
                &w_sum,
                prf.gmask_sum,
            ));
            tc.online_claims[2].push(JointLinearClaimExt10::hvzk_terminal_weld(
                Vec::new(),
                gm_limb_ids,
                &w_at,
                rho,
                term.sub(eq_mle_ext10(&z6, &ch[..6]).mul(l_r).mul(v_ev)),
            ));
            tc.sec_sec_proofs.push(SecSecEinSumOpening {
                prf,
                left_at_r: l_r,
            });
        }));
    }

    // 16. `ss_gqa_aog`:
    {
        let z18 = z_tr.squeeze_ext10_vec(b"aog_z", 18, true);
        let aog_ev = eval_init(1, M1_AO_G, &z18, &mut init_evs);
        let raog_ev = eval_init(1, M1_REM_AOG, &z18, &mut init_evs);
        let aoh_ext: Vec<Ext10> = m1[M1_AO_H].par_iter().map(|&v| Ext10::from_bb(v)).collect();
        let sg_ext: Vec<Ext10> = m1[M1_SIG_GATE]
            .par_iter()
            .map(|&v| Ext10::from_bb(v))
            .collect();
        ein_inputs.push(EinSumProverInput {
            left_tab: aoh_ext,
            right_tab: sg_ext,
            mu_s: 18,
            kappa: 0,
            z_s: z18.clone(),
            spec_name: "ss_gqa_aog".to_string(),
        });
        ein_finishes.push(Box::new(move |sol, tc| {
            tc.online_claims[1].push(JointLinearClaimExt10::point_eval(
                M1_AO_G,
                z18.clone(),
                aog_ev,
            ));
            tc.online_claims[1].push(JointLinearClaimExt10::point_eval(
                M1_REM_AOG,
                z18.clone(),
                raog_ev,
            ));
            let SolvedEinSumExt10 {
                prf,
                rho,
                challenges: ch,
                left_at_r: l_r,
                term,
                ..
            } = sol;
            tc.online_claims[1].push(JointLinearClaimExt10::point_eval(M1_AO_H, ch.clone(), l_r));
            let sg_ev = tc.push_term_eval(&mats_all, 1, M1_SIG_GATE, ch.clone());
            let (w_sum, w_at) = GMaskExt10::build_spec_weights(gm_specs_ref, "ss_gqa_aog", &ch);
            tc.online_claims[2].push(JointLinearClaimExt10::gmask_sum_claim(
                gm_limb_ids,
                &w_sum,
                prf.gmask_sum,
            ));
            tc.online_claims[2].push(JointLinearClaimExt10::hvzk_terminal_weld(
                Vec::new(),
                gm_limb_ids,
                &w_at,
                rho,
                term.sub(eq_mle_ext10(&z18, &ch).mul(l_r).mul(sg_ev)),
            ));
            tc.sec_sec_proofs.push(SecSecEinSumOpening {
                prf,
                left_at_r: l_r,
            });
        }));
    }

    // 17. `ss_mlp_swiglu`:
    {
        let z21 = z_tr.squeeze_ext10_vec(b"swg_z", 21, true);
        let sw_ev = eval_init(2, M2_SWIGLU, &z21, &mut init_evs);
        let rsw_ev = eval_init(2, M2_REM_SWIGLU, &z21, &mut init_evs);
        let gs_ext: Vec<Ext10> = m2[M2_GATE_SILU]
            .par_iter()
            .map(|&v| Ext10::from_bb(v))
            .collect();
        let up_ext: Vec<Ext10> = m2[M2_MLP_UP]
            .par_iter()
            .map(|&v| Ext10::from_bb(v))
            .collect();
        ein_inputs.push(EinSumProverInput {
            left_tab: gs_ext,
            right_tab: up_ext,
            mu_s: 21,
            kappa: 0,
            z_s: z21.clone(),
            spec_name: "ss_mlp_swiglu".to_string(),
        });
        ein_finishes.push(Box::new(move |sol, tc| {
            tc.online_claims[2].push(JointLinearClaimExt10::point_eval(
                M2_SWIGLU,
                z21.clone(),
                sw_ev,
            ));
            tc.online_claims[2].push(JointLinearClaimExt10::point_eval(
                M2_REM_SWIGLU,
                z21.clone(),
                rsw_ev,
            ));
            let SolvedEinSumExt10 {
                prf,
                rho,
                challenges: ch,
                left_at_r: l_r,
                term,
                ..
            } = sol;
            tc.online_claims[2].push(JointLinearClaimExt10::point_eval(
                M2_GATE_SILU,
                ch.clone(),
                l_r,
            ));
            let (w_sum, w_at) = GMaskExt10::build_spec_weights(gm_specs_ref, "ss_mlp_swiglu", &ch);
            tc.online_claims[2].push(JointLinearClaimExt10::gmask_sum_claim(
                gm_limb_ids,
                &w_sum,
                prf.gmask_sum,
            ));
            tc.online_claims[2].push(JointLinearClaimExt10::hvzk_terminal_weld(
                vec![LinearTermExt10::PointEval {
                    subtable: M2_MLP_UP,
                    point: ch.clone(),
                    weight: eq_mle_ext10(&z21, &ch).mul(l_r),
                }],
                gm_limb_ids,
                &w_at,
                rho,
                term,
            ));
            tc.sec_sec_proofs.push(SecSecEinSumOpening {
                prf,
                left_at_r: l_r,
            });
        }));
    }

    // 18..29: `RMSNorm` `4 × 3` bilinear checks:
    let build_rms_xin_vec = |g_idx: usize| -> Vec<Ext10> {
        match g_idx {
            0 => {
                let mut v = vec![Ext10::ZERO; 1 << 20];
                for slot in 0..32 {
                    for td in 0..(1 << 14) {
                        v[td + (slot << 14)] = Ext10::from_bb(m2[M2_H_IN][td + (slot << 14)]);
                    }
                }
                for l in 0..32 {
                    for td in 0..(1 << 14) {
                        v[td + ((32 + l) << 14)] = Ext10::from_bb(m2[M2_H_MID][td + (l << 14)]);
                    }
                }
                v
            }
            1 => {
                let mut v = vec![Ext10::ZERO; 1 << 21];
                for g in 0..18 {
                    for t in 0..16 {
                        for dh in 0..2048 {
                            let c0 = m0[M0_CONV_SILU][dh + (t << 13) + (g << 17)];
                            let c1 = m0[M0_CONV_SILU][dh + 2048 + (t << 13) + (g << 17)];
                            let yw = m0[M0_Y_WY][dh + (t << 11) + (g << 15)];
                            v[dh + (t << 11) + ((3 * g) << 15)] = Ext10::from_bb(bmul(2, c0));
                            v[dh + (t << 11) + ((3 * g + 1) << 15)] = Ext10::from_bb(bmul(2, c1));
                            v[dh + (t << 11) + ((3 * g + 2) << 15)] = Ext10::from_bb(yw);
                        }
                    }
                }
                v
            }
            _ => {
                let mut v = vec![Ext10::ZERO; 1 << 19];
                for q in 0..8 {
                    for t in 0..16 {
                        for hq in 0..8 {
                            for d in 0..256 {
                                let qr = m1[M1_Q_RAW][d + (hq << 8) + (t << 11) + (q << 15)];
                                v[d + (hq << 8) + (t << 12) + (q << 16)] =
                                    Ext10::from_bb(bmul(2, qr));
                            }
                        }
                        for hk in 0..2 {
                            for d in 0..256 {
                                let kr = m1[M1_K_RAW][d + (hk << 8) + (t << 9) + (q << 13)];
                                v[d + ((8 + hk) << 8) + (t << 12) + (q << 16)] =
                                    Ext10::from_bb(bmul(2, kr));
                            }
                        }
                    }
                }
                v
            }
        }
    };

    fn discharge_rms_xin(
        g_idx: usize,
        pt: &[Ext10],
        expected_val: Ext10,
        onl_cl: &mut [Vec<JointLinearClaimExt10>; 4],
    ) {
        match g_idx {
            0 => {
                let s5 = pt[19];
                let pt19 = pt[..19].to_vec();
                onl_cl[2].push(JointLinearClaimExt10 {
                    terms: vec![
                        LinearTermExt10::PointEval {
                            subtable: M2_H_IN,
                            point: pt19.clone(),
                            weight: Ext10::ONE.sub(s5),
                        },
                        LinearTermExt10::PointEval {
                            subtable: M2_H_MID,
                            point: pt19,
                            weight: s5,
                        },
                    ],
                    rhs: expected_val,
                });
            }
            1 => {
                let eq_gk = build_eq_table_lsb_ext10(&pt[15..21]);
                let mut terms = Vec::with_capacity(54);
                let two = Ext10::from_bb(2);
                for g in 0..18 {
                    let g_bits = bits_to_ext10(g, 5);
                    terms.push(LinearTermExt10::PointEval {
                        subtable: M0_CONV_SILU,
                        point: concat_pts(&[
                            &pt[..11],
                            &[Ext10::ZERO, Ext10::ZERO],
                            &pt[11..15],
                            &g_bits,
                        ]),
                        weight: two.mul(eq_gk[3 * g]),
                    });
                    terms.push(LinearTermExt10::PointEval {
                        subtable: M0_CONV_SILU,
                        point: concat_pts(&[
                            &pt[..11],
                            &[Ext10::ONE, Ext10::ZERO],
                            &pt[11..15],
                            &g_bits,
                        ]),
                        weight: two.mul(eq_gk[3 * g + 1]),
                    });
                    terms.push(LinearTermExt10::PointEval {
                        subtable: M0_Y_WY,
                        point: concat_pts(&[&pt[..15], &g_bits]),
                        weight: eq_gk[3 * g + 2],
                    });
                }
                onl_cl[0].push(JointLinearClaimExt10 {
                    terms,
                    rhs: expected_val,
                });
            }
            _ => {
                let two = Ext10::from_bb(2);
                let (h1, h2, h3) = (pt[9], pt[10], pt[11]);
                let w_q = two.mul(Ext10::ONE.sub(h3));
                let w_k = two.mul(h3).mul(Ext10::ONE.sub(h2)).mul(Ext10::ONE.sub(h1));
                onl_cl[1].push(JointLinearClaimExt10 {
                    terms: vec![
                        LinearTermExt10::PointEval {
                            subtable: M1_Q_RAW,
                            point: concat_pts(&[&pt[..11], &pt[12..19]]),
                            weight: w_q,
                        },
                        LinearTermExt10::PointEval {
                            subtable: M1_K_RAW,
                            point: concat_pts(&[&pt[..9], &pt[12..19]]),
                            weight: w_k,
                        },
                    ],
                    rhs: expected_val,
                });
            }
        }
    }

    for (g_idx, cfg) in RMS_CFGS.iter().enumerate() {
        let b = cfg.grp * RGRP_STRIDE;
        let mf = cfg.log_d + cfg.m_row;
        let mr = cfg.m_row;
        let log_d = cfg.log_d;
        let specs = [
            ["ss_rms0_sq", "ss_rms0_p4u", "ss_rms0_p2r", "ss_rms0_xrho"],
            ["ss_rms1_sq", "ss_rms1_p4u", "ss_rms1_p2r", "ss_rms1_xrho"],
            ["ss_rms2_sq", "ss_rms2_p4u", "ss_rms2_p2r", "ss_rms2_xrho"],
        ][g_idx];
        let xin_vec = build_rms_xin_vec(g_idx);

        // sq:
        let z_sq = z_tr.squeeze_ext10_vec(b"rmssq_z", mf, true);
        let sqlo = eval_init(3, b + RGRP_SQLO, &z_sq, &mut init_evs);
        let sqhi = eval_init(3, b + RGRP_SQHI, &z_sq, &mut init_evs);
        let rsq = eval_init(3, b + RGRP_RSQ, &z_sq, &mut init_evs);
        ein_inputs.push(EinSumProverInput {
            left_tab: xin_vec.clone(),
            right_tab: xin_vec.clone(),
            mu_s: mf,
            kappa: 0,
            z_s: z_sq.clone(),
            spec_name: specs[0].to_string(),
        });
        ein_finishes.push(Box::new(move |sol, tc| {
            tc.online_claims[3].push(JointLinearClaimExt10::point_eval(
                b + RGRP_SQLO,
                z_sq.clone(),
                sqlo,
            ));
            tc.online_claims[3].push(JointLinearClaimExt10::point_eval(
                b + RGRP_SQHI,
                z_sq.clone(),
                sqhi,
            ));
            tc.online_claims[3].push(JointLinearClaimExt10::point_eval(
                b + RGRP_RSQ,
                z_sq.clone(),
                rsq,
            ));
            let SolvedEinSumExt10 {
                prf,
                rho,
                challenges: ch,
                left_at_r: l_sq,
                term,
                ..
            } = sol;
            discharge_rms_xin(g_idx, &ch, l_sq, &mut tc.online_claims);
            let (ws, wa) = GMaskExt10::build_spec_weights(gm_specs_ref, specs[0], &ch);
            tc.online_claims[2].push(JointLinearClaimExt10::gmask_sum_claim(
                gm_limb_ids,
                &ws,
                prf.gmask_sum,
            ));
            tc.online_claims[2].push(JointLinearClaimExt10::hvzk_terminal_weld(
                Vec::new(),
                gm_limb_ids,
                &wa,
                rho,
                term.sub(eq_mle_ext10(&z_sq, &ch).mul(l_sq).mul(l_sq)),
            ));
            tc.sec_sec_proofs.push(SecSecEinSumOpening {
                prf,
                left_at_r: l_sq,
            });
        }));

        // p4u:
        let z_p4 = z_tr.squeeze_ext10_vec(b"rmsp4_z", mr, true);
        let mslo = eval_init(3, b + RGRP_MS_LO, &z_p4, &mut init_evs);
        let mshi = eval_init(3, b + RGRP_MS_HI, &z_p4, &mut init_evs);
        let rn = eval_init(3, b + RGRP_RNORM, &z_p4, &mut init_evs);
        let p4_ext: Vec<Ext10> = m3[b + RGRP_POW4]
            .iter()
            .map(|&v| Ext10::from_bb(v))
            .collect();
        let um_ext: Vec<Ext10> = m3[b + RGRP_UMS]
            .iter()
            .map(|&v| Ext10::from_bb(v))
            .collect();
        ein_inputs.push(EinSumProverInput {
            left_tab: p4_ext,
            right_tab: um_ext,
            mu_s: mr,
            kappa: 0,
            z_s: z_p4.clone(),
            spec_name: specs[1].to_string(),
        });
        ein_finishes.push(Box::new(move |sol, tc| {
            tc.online_claims[3].push(JointLinearClaimExt10::point_eval(
                b + RGRP_MS_LO,
                z_p4.clone(),
                mslo,
            ));
            tc.online_claims[3].push(JointLinearClaimExt10::point_eval(
                b + RGRP_MS_HI,
                z_p4.clone(),
                mshi,
            ));
            tc.online_claims[3].push(JointLinearClaimExt10::point_eval(
                b + RGRP_RNORM,
                z_p4.clone(),
                rn,
            ));
            let SolvedEinSumExt10 {
                prf,
                rho,
                challenges: ch,
                left_at_r: l_p4,
                term,
                ..
            } = sol;
            tc.online_claims[3].push(JointLinearClaimExt10::point_eval(
                b + RGRP_POW4,
                ch.clone(),
                l_p4,
            ));
            let um_ev = tc.push_term_eval(&mats_all, 3, b + RGRP_UMS, ch.clone());
            let (ws, wa) = GMaskExt10::build_spec_weights(gm_specs_ref, specs[1], &ch);
            tc.online_claims[2].push(JointLinearClaimExt10::gmask_sum_claim(
                gm_limb_ids,
                &ws,
                prf.gmask_sum,
            ));
            tc.online_claims[2].push(JointLinearClaimExt10::hvzk_terminal_weld(
                Vec::new(),
                gm_limb_ids,
                &wa,
                rho,
                term.sub(eq_mle_ext10(&z_p4, &ch).mul(l_p4).mul(um_ev)),
            ));
            tc.sec_sec_proofs.push(SecSecEinSumOpening {
                prf,
                left_at_r: l_p4,
            });
        }));

        // p2r:
        let z_p2 = z_tr.squeeze_ext10_vec(b"rmsp2_z", mr, true);
        let rm_ev = eval_init(3, b + RGRP_RMLUT, &z_p2, &mut init_evs);
        let hp_ev = eval_init(3, b + RGRP_HPOW2, &z_p2, &mut init_evs);
        let rr_ev = eval_init(3, b + RGRP_RRHO, &z_p2, &mut init_evs);
        let p2_ext: Vec<Ext10> = m3[b + RGRP_POW2]
            .iter()
            .map(|&v| Ext10::from_bb(v))
            .collect();
        let rho_row_ext: Vec<Ext10> = (0..(1usize << mr))
            .map(|r| Ext10::from_bb(m3[b + RGRP_RHO_LO][r] + 4096 * m3[b + RGRP_RHO_HI][r]))
            .collect();
        ein_inputs.push(EinSumProverInput {
            left_tab: p2_ext,
            right_tab: rho_row_ext.clone(),
            mu_s: mr,
            kappa: 0,
            z_s: z_p2.clone(),
            spec_name: specs[2].to_string(),
        });
        ein_finishes.push(Box::new(move |sol, tc| {
            tc.online_claims[3].push(JointLinearClaimExt10::point_eval(
                b + RGRP_RMLUT,
                z_p2.clone(),
                rm_ev,
            ));
            tc.online_claims[3].push(JointLinearClaimExt10::point_eval(
                b + RGRP_HPOW2,
                z_p2.clone(),
                hp_ev,
            ));
            tc.online_claims[3].push(JointLinearClaimExt10::point_eval(
                b + RGRP_RRHO,
                z_p2.clone(),
                rr_ev,
            ));
            let SolvedEinSumExt10 {
                prf,
                rho,
                challenges: ch,
                left_at_r: l_p2,
                term,
                ..
            } = sol;
            tc.online_claims[3].push(JointLinearClaimExt10::point_eval(
                b + RGRP_POW2,
                ch.clone(),
                l_p2,
            ));
            let rlo = tc.push_term_eval(&mats_all, 3, b + RGRP_RHO_LO, ch.clone());
            let rhi = tc.push_term_eval(&mats_all, 3, b + RGRP_RHO_HI, ch.clone());
            let rho_ev = rlo.add(rhi.scale_bb(4096));
            let (ws, wa) = GMaskExt10::build_spec_weights(gm_specs_ref, specs[2], &ch);
            tc.online_claims[2].push(JointLinearClaimExt10::gmask_sum_claim(
                gm_limb_ids,
                &ws,
                prf.gmask_sum,
            ));
            tc.online_claims[2].push(JointLinearClaimExt10::hvzk_terminal_weld(
                Vec::new(),
                gm_limb_ids,
                &wa,
                rho,
                term.sub(eq_mle_ext10(&z_p2, &ch).mul(l_p2).mul(rho_ev)),
            ));
            tc.sec_sec_proofs.push(SecSecEinSumOpening {
                prf,
                left_at_r: l_p2,
            });
        }));

        // xrho:
        let z_xr = z_tr.squeeze_ext10_vec(b"rmsxr_z", mf, true);
        let uq_ev = eval_init(3, b + RGRP_UQ9, &z_xr, &mut init_evs);
        let ru_ev = eval_init(3, b + RGRP_RU, &z_xr, &mut init_evs);
        let rho_full_ext: Vec<Ext10> = (0..(1usize << mf))
            .into_par_iter()
            .map(|idx| rho_row_ext[idx >> log_d])
            .collect();
        ein_inputs.push(EinSumProverInput {
            left_tab: xin_vec,
            right_tab: rho_full_ext,
            mu_s: mf,
            kappa: 0,
            z_s: z_xr.clone(),
            spec_name: specs[3].to_string(),
        });
        ein_finishes.push(Box::new(move |sol, tc| {
            tc.online_claims[3].push(JointLinearClaimExt10::point_eval(
                b + RGRP_UQ9,
                z_xr.clone(),
                uq_ev,
            ));
            tc.online_claims[3].push(JointLinearClaimExt10::point_eval(
                b + RGRP_RU,
                z_xr.clone(),
                ru_ev,
            ));
            let SolvedEinSumExt10 {
                prf,
                rho,
                challenges: ch,
                left_at_r: l_xr,
                term,
                ..
            } = sol;
            discharge_rms_xin(g_idx, &ch, l_xr, &mut tc.online_claims);
            let r_row_pt = ch[log_d..].to_vec();
            let rlo2 = tc.push_term_eval(&mats_all, 3, b + RGRP_RHO_LO, r_row_pt.clone());
            let rhi2 = tc.push_term_eval(&mats_all, 3, b + RGRP_RHO_HI, r_row_pt);
            let rho_ev2 = rlo2.add(rhi2.scale_bb(4096));
            let (ws, wa) = GMaskExt10::build_spec_weights(gm_specs_ref, specs[3], &ch);
            tc.online_claims[2].push(JointLinearClaimExt10::gmask_sum_claim(
                gm_limb_ids,
                &ws,
                prf.gmask_sum,
            ));
            tc.online_claims[2].push(JointLinearClaimExt10::hvzk_terminal_weld(
                Vec::new(),
                gm_limb_ids,
                &wa,
                rho,
                term.sub(eq_mle_ext10(&z_xr, &ch).mul(l_xr).mul(rho_ev2)),
            ));
            tc.sec_sec_proofs.push(SecSecEinSumOpening {
                prf,
                left_at_r: l_xr,
            });
        }));
    }

    // Step F: Direct Zero-Round Linear Welds (squeeze `z_*` from `z_tr`, push init evals to `init_evs`):
    let z_dt = z_tr.squeeze_ext10_vec(b"emb_zdt", 14, true);
    let h0_pt = concat_pts(&[&z_dt, &bits_to_ext10(0, 5)]);
    let h0_ev = eval_init(2, M2_H_CARRY, &h0_pt, &mut init_evs);

    let z_pad = z_tr.squeeze_ext10_vec(b"pad_zdt", 14, true);
    let g_pad = z_tr.squeeze_ext10(b"pad_gam", true);
    let z_weld = z_tr.squeeze_ext10_vec(b"xlayer_zweld", 19, true);

    let z_r1 = z_tr.squeeze_ext10_vec(b"res1_z", 19, true);
    let hm_ev = eval_init(2, M2_H_MID, &z_r1, &mut init_evs);
    let eq_zl_r1 = build_eq_table_lsb_ext10(&z_r1[14..19]);
    let mut hin_val = Ext10::ZERO;
    let mut hin_terms = Vec::with_capacity(24);
    for (l, &eq_l) in eq_zl_r1[..24].iter().enumerate() {
        let pt = concat_pts(&[&z_r1[..14], &bits_to_ext10(l, 5)]);
        hin_val = hin_val.add(eq_l.mul(mle_eval_bb_at_ext10(&m2[M2_H_IN], &pt)));
        hin_terms.push(LinearTermExt10::PointEval {
            subtable: M2_H_IN,
            point: pt,
            weight: eq_l,
        });
    }
    init_evs.push(hin_val);

    let mut gdn_val = Ext10::ZERO;
    let mut gdn_terms = Vec::with_capacity(18);
    for (g, &l) in GDN_LAYER_INDICES.iter().enumerate() {
        let pt = concat_pts(&[&z_r1[..14], &bits_to_ext10(g, 5)]);
        gdn_val = gdn_val.add(eq_zl_r1[l].mul(mle_eval_bb_at_ext10(&m0[M0_ATTN_OUT], &pt)));
        gdn_terms.push(LinearTermExt10::PointEval {
            subtable: M0_ATTN_OUT,
            point: pt,
            weight: eq_zl_r1[l],
        });
    }
    init_evs.push(gdn_val);

    let mut gqa_val = Ext10::ZERO;
    let mut gqa_terms = Vec::with_capacity(6);
    for (q, &l) in GQA_LAYER_INDICES.iter().enumerate() {
        let pt = concat_pts(&[&z_r1[..14], &bits_to_ext10(q, 3)]);
        gqa_val = gqa_val.add(eq_zl_r1[l].mul(mle_eval_bb_at_ext10(&m1[M1_ATTN_OUT], &pt)));
        gqa_terms.push(LinearTermExt10::PointEval {
            subtable: M1_ATTN_OUT,
            point: pt,
            weight: eq_zl_r1[l],
        });
    }
    init_evs.push(gqa_val);

    let z_r2 = z_tr.squeeze_ext10_vec(b"res2_z", 19, true);

    let mut rms_z_triples = Vec::with_capacity(3);
    for cfg in RMS_CFGS {
        let mb = cfg.log_d - 4 + cfg.m_row;
        let mr = cfg.m_row;
        let z_kr = z_tr.squeeze_ext10_vec(b"rmsb_z", mb, true);
        let z_ms = z_tr.squeeze_ext10_vec(b"rmsms_z", mr, true);
        let z_dr = z_tr.squeeze_ext10_vec(b"rmsdr_z", mr, true);
        rms_z_triples.push((z_kr, z_ms, z_dr));
    }

    let z13_spin = z_tr.squeeze_ext10_vec(b"spin_z", 13, true);
    let spin_ev = eval_init(0, M0_SP_IN, &z13_spin, &mut init_evs);
    let a_ev_spin = eval_init(0, M0_A_PROJ, &z13_spin, &mut init_evs);
    let dt_pt = concat_pts(&[&z13_spin[..4], &z13_spin[8..13]]);
    let dt_ev = weights.eval_subtable_point(WST_GDN_DT, &dt_pt);
    init_evs.push(dt_ev);

    let z_gd = z_tr.squeeze_ext10_vec(b"gmd_z", 13, true);
    let z10_sm = z_tr.squeeze_ext10_vec(b"smrow_z", 10, true);

    // Record `z_tr` parallel squeeze turn on `tr`, then run ALL 64 `BlindedEinSumExt10`s in 22 lockstep rounds!
    assert_eq!(ein_inputs.len(), 64);
    tr.record_parallel_squeeze_turn(z_tr.oracle_calls() - base_z_oracle);
    let solved_einsums = prove_lockstep_einsum_batch_ext10(ein_inputs, &init_evs, &gmask, &mut tr);

    // Execute all 64 terminal closures in exact order `0..64`:
    for (fin, sol) in ein_finishes.into_iter().zip(solved_einsums) {
        fin(sol, &mut tctx);
    }

    // Append Step F claims in exact Verifier order:
    {
        tctx.online_claims[2].push(JointLinearClaimExt10::point_eval(M2_H_CARRY, h0_pt, h0_ev));
        let eq_t = build_eq_table_lsb_ext10(&z_dt[10..14]);
        let scale_emb_bb = Ext10::from_bb((S_RES / S_W) as u32);
        let mut emb_terms = Vec::with_capacity(16);
        for (t, &tid) in prompt_tokens.iter().enumerate() {
            emb_terms.push((
                WST_EMBED,
                concat_pts(&[&z_dt[..10], &bits_to_ext10(tid as usize, 18)]),
                scale_emb_bb.mul(eq_t[t]),
            ));
        }
        tctx.weight_claims.push(PublicWeightClaim24L {
            terms: emb_terms,
            rhs: h0_ev,
        });
    }
    {
        let mut terms_pad = Vec::with_capacity(22);
        let mut gp = Ext10::ONE;
        for b_idx in 25..32 {
            let pt = concat_pts(&[&z_pad, &bits_to_ext10(b_idx, 5)]);
            terms_pad.push(LinearTermExt10::PointEval {
                subtable: M2_H_IN,
                point: pt.clone(),
                weight: gp,
            });
            gp = gp.mul(g_pad);
            terms_pad.push(LinearTermExt10::PointEval {
                subtable: M2_H_CARRY,
                point: pt,
                weight: gp,
            });
            gp = gp.mul(g_pad);
        }
        for l_idx in 24..32 {
            let pt = concat_pts(&[&z_pad, &bits_to_ext10(l_idx, 5)]);
            terms_pad.push(LinearTermExt10::PointEval {
                subtable: M2_H_MID,
                point: pt,
                weight: gp,
            });
            gp = gp.mul(g_pad);
        }
        tctx.online_claims[2].push(JointLinearClaimExt10 {
            terms: terms_pad,
            rhs: Ext10::ZERO,
        });
    }
    {
        tctx.online_claims[2].push(JointLinearClaimExt10 {
            terms: vec![
                LinearTermExt10::PointEval {
                    subtable: M2_H_IN,
                    point: z_weld.clone(),
                    weight: Ext10::ONE,
                },
                LinearTermExt10::PointEval {
                    subtable: M2_H_CARRY,
                    point: z_weld,
                    weight: Ext10::ONE.neg(),
                },
            ],
            rhs: Ext10::ZERO,
        });
    }
    {
        tctx.online_claims[2].push(JointLinearClaimExt10::point_eval(M2_H_MID, z_r1, hm_ev));
        tctx.online_claims[2].push(JointLinearClaimExt10 {
            terms: hin_terms,
            rhs: hin_val,
        });
        tctx.online_claims[0].push(JointLinearClaimExt10 {
            terms: gdn_terms,
            rhs: gdn_val,
        });
        tctx.online_claims[1].push(JointLinearClaimExt10 {
            terms: gqa_terms,
            rhs: gqa_val,
        });
    }
    {
        let eq_zl = build_eq_table_lsb_ext10(&z_r2[14..19]);
        let mut terms_r2 = Vec::with_capacity(26);
        for (l, &eq_l) in eq_zl[..24].iter().enumerate() {
            terms_r2.push(LinearTermExt10::PointEval {
                subtable: M2_H_CARRY,
                point: concat_pts(&[&z_r2[..14], &bits_to_ext10(l + 1, 5)]),
                weight: eq_l,
            });
        }
        terms_r2.push(LinearTermExt10::PointEval {
            subtable: M2_H_MID,
            point: z_r2.clone(),
            weight: Ext10::ONE.neg(),
        });
        terms_r2.push(LinearTermExt10::PointEval {
            subtable: M2_MLP_OUT,
            point: z_r2,
            weight: Ext10::ONE.neg(),
        });
        tctx.online_claims[2].push(JointLinearClaimExt10 {
            terms: terms_r2,
            rhs: Ext10::ZERO,
        });
    }
    let half_ext = Ext10::from_bb(INV2_BB);
    for ((g_idx, cfg), (z_kr, z_ms, z_dr)) in RMS_CFGS.iter().enumerate().zip(rms_z_triples) {
        let b = cfg.grp * RGRP_STRIDE;
        let n_blk = 1u32 << (cfg.log_d - 4);
        let div_ms = (1u32 << cfg.log_d) / 32;
        let z_sq_half = concat_pts(&[&[half_ext; 4], &z_kr]);
        tctx.online_claims[3].push(JointLinearClaimExt10 {
            terms: vec![
                LinearTermExt10::PointEval {
                    subtable: b + RGRP_SQLO,
                    point: z_sq_half.clone(),
                    weight: Ext10::from_bb(16),
                },
                LinearTermExt10::PointEval {
                    subtable: b + RGRP_SQHI,
                    point: z_sq_half,
                    weight: Ext10::from_bb(16 * 8192),
                },
                LinearTermExt10::PointEval {
                    subtable: b + RGRP_B128_LO,
                    point: z_kr.clone(),
                    weight: Ext10::from_bb(32).neg(),
                },
                LinearTermExt10::PointEval {
                    subtable: b + RGRP_B128_HI,
                    point: z_kr.clone(),
                    weight: Ext10::from_bb(32 * 8192).neg(),
                },
                LinearTermExt10::PointEval {
                    subtable: b + RGRP_RB128,
                    point: z_kr,
                    weight: Ext10::ONE.neg(),
                },
            ],
            rhs: Ext10::ZERO,
        });
        let halfs_k = vec![half_ext; cfg.log_d - 4];
        let z_b_half = concat_pts(&[&halfs_k, &z_ms]);
        let act_r = eval_rms_group_act_mle(g_idx, &z_ms);
        tctx.online_claims[3].push(JointLinearClaimExt10 {
            terms: vec![
                LinearTermExt10::PointEval {
                    subtable: b + RGRP_B128_LO,
                    point: z_b_half.clone(),
                    weight: Ext10::from_bb(n_blk),
                },
                LinearTermExt10::PointEval {
                    subtable: b + RGRP_B128_HI,
                    point: z_b_half,
                    weight: Ext10::from_bb(n_blk * 8192),
                },
                LinearTermExt10::PointEval {
                    subtable: b + RGRP_MS_LO,
                    point: z_ms.clone(),
                    weight: Ext10::from_bb(div_ms).neg(),
                },
                LinearTermExt10::PointEval {
                    subtable: b + RGRP_MS_HI,
                    point: z_ms.clone(),
                    weight: Ext10::from_bb(div_ms * 8192).neg(),
                },
                LinearTermExt10::PointEval {
                    subtable: b + RGRP_RMS,
                    point: z_ms,
                    weight: Ext10::ONE.neg(),
                },
            ],
            rhs: act_r.scale_bb(div_ms).neg(),
        });
        tctx.online_claims[3].push(JointLinearClaimExt10 {
            terms: vec![
                LinearTermExt10::PointEval {
                    subtable: b + RGRP_POW2,
                    point: z_dr.clone(),
                    weight: Ext10::ONE,
                },
                LinearTermExt10::PointEval {
                    subtable: b + RGRP_RRHO,
                    point: z_dr.clone(),
                    weight: Ext10::ONE.neg(),
                },
                LinearTermExt10::PointEval {
                    subtable: b + RGRP_DIFF_RHO,
                    point: z_dr,
                    weight: Ext10::ONE.neg(),
                },
            ],
            rhs: Ext10::ONE,
        });
    }
    {
        tctx.online_claims[0].push(JointLinearClaimExt10::point_eval(
            M0_SP_IN,
            z13_spin.clone(),
            spin_ev,
        ));
        tctx.online_claims[0].push(JointLinearClaimExt10::point_eval(
            M0_A_PROJ, z13_spin, a_ev_spin,
        ));
        tctx.weight_claims
            .push(PublicWeightClaim24L::point_eval(WST_GDN_DT, dt_pt, dt_ev));

        let (zh, zj, zg) = (&z_gd[..4], &z_gd[4..8], &z_gd[8..13]);
        let eq_zj = build_eq_table_lsb_ext10(zj);
        let d_terms: Vec<LinearTermExt10> = (0..16)
            .map(|j| {
                let jb = bits_to_ext10(j, 4);
                LinearTermExt10::PointEval {
                    subtable: M0_GAMMA,
                    point: concat_pts(&[zh, &jb, &jb, zg]),
                    weight: eq_zj[j],
                }
            })
            .collect();
        tctx.online_claims[0].push(JointLinearClaimExt10 {
            terms: d_terms,
            rhs: eval_lt_const_mle(zg, NUM_GDN_LAYERS).scale_bb(512),
        });
    }
    {
        let z14_half = concat_pts(&[&[half_ext; 4], &z10_sm]);
        tctx.online_claims[1].push(JointLinearClaimExt10 {
            terms: vec![LinearTermExt10::PointEval {
                subtable: M1_SEL_MAX,
                point: z14_half.clone(),
                weight: Ext10::from_bb(16),
            }],
            rhs: eval_lt_const_mle(&z10_sm[7..10], NUM_GQA_LAYERS),
        });
        tctx.online_claims[1].push(JointLinearClaimExt10 {
            terms: vec![
                LinearTermExt10::PointEval {
                    subtable: M1_E_SM,
                    point: z14_half,
                    weight: Ext10::from_bb(16),
                },
                LinearTermExt10::PointEval {
                    subtable: M1_Z_SM,
                    point: z10_sm.clone(),
                    weight: Ext10::ONE.neg(),
                },
            ],
            rhs: Ext10::ZERO,
        });
        tctx.online_claims[1].push(JointLinearClaimExt10 {
            terms: vec![
                LinearTermExt10::PointEval {
                    subtable: M1_Z_SM,
                    point: z10_sm.clone(),
                    weight: Ext10::ONE,
                },
                LinearTermExt10::PointEval {
                    subtable: M1_Z_SM_M1,
                    point: z10_sm.clone(),
                    weight: Ext10::ONE.neg(),
                },
            ],
            rhs: eval_lt_const_mle(&z10_sm[7..10], NUM_GQA_LAYERS),
        });
    }

    absorb_terminal_einsum_batch(
        &mut tr,
        &tctx.term_evs,
        &tctx.weight_matmul_proofs,
        &tctx.sec_sec_proofs,
    );

    // Step G: Open `PublicWeightOpeningProof24L` + 4-Matrix Joint Online ZK WHIR Batch!
    let weight_whir_proof = open_public_weight_whir_24l(weights, &tctx.weight_claims, &mut tr);
    let online_whir_proof = open_online_whir_batch_24l(
        &online_batch,
        [
            &tctx.online_claims[0],
            &tctx.online_claims[1],
            &tctx.online_claims[2],
            &tctx.online_claims[3],
        ],
        &mut tr,
    );
    debug_assert_eq!(
        tr.interactive_rounds(),
        FULL_24L_EXPECTED_INTERACTIVE_ROUNDS
    );

    let d1b_eval_count = d1b_evs.len() as u16;
    let init_eval_count = init_evs.len() as u16;
    let mut linear_point_evals =
        Vec::with_capacity(d1b_evs.len() + init_evs.len() + tctx.term_evs.len());
    linear_point_evals.extend_from_slice(&d1b_evs);
    linear_point_evals.extend_from_slice(&init_evs);
    linear_point_evals.extend_from_slice(&tctx.term_evs);

    let _ = wit.logits_i32;
    Ok(Full24LayerQwen35Receipt {
        model_root: weights.model_root,
        prompt_tokens: *prompt_tokens,
        emitted_next_token_id: wit.emitted_token_id,
        claimed_max_logit: wit.claimed_max_logit,
        online_tree_nonce,
        online_joint_root,
        range_d1b_proofs: all_d1b_proofs,
        lut_d1b_proofs,
        weight_matmul_proofs: tctx.weight_matmul_proofs,
        pub_ind_proofs: tctx.pub_ind_proofs,
        sec_sec_proofs: tctx.sec_sec_proofs,
        d1b_eval_count,
        init_eval_count,
        linear_point_evals,
        weight_whir_proof,
        online_whir_proof,
    })
}

fn eval_rms_group_act_mle(g_idx: usize, z_row: &[Ext10]) -> Ext10 {
    match g_idx {
        0 => {
            let s5 = z_row[9];
            let s_lo = &z_row[4..9];
            Ext10::ONE
                .sub(s5)
                .mul(eval_lt_const_mle(s_lo, 25))
                .add(s5.mul(eval_lt_const_mle(s_lo, 24)))
        }
        1 => eval_lt_const_mle(&z_row[8..14], 54),
        _ => eval_lt_const_mle(&z_row[..4], 10).mul(eval_lt_const_mle(&z_row[8..11], 6)),
    }
}

#[inline]
fn ext10_is_canonical(x: Ext10) -> bool {
    x.is_canonical()
}

fn d1b_proof_is_canonical(p: &D1bRangeExt10Proof) -> bool {
    ext10_is_canonical(p.root_q)
        && ext10_is_canonical(p.rem_leaf_eval)
        && ext10_is_canonical(p.mult_leaf_eval)
        && p.layers.iter().all(|l| {
            ext10_is_canonical(l.p_lo)
                && ext10_is_canonical(l.p_hi)
                && ext10_is_canonical(l.q_lo)
                && ext10_is_canonical(l.q_hi)
                && l.rounds
                    .iter()
                    .all(|m| m.iter().copied().all(ext10_is_canonical))
        })
}

fn blinded_einsum_is_canonical(p: &BlindedEinSumExt10Proof) -> bool {
    ext10_is_canonical(p.gmask_sum)
        && p.rounds
            .iter()
            .all(|r| r.iter().copied().all(ext10_is_canonical))
}

fn cascade_levels_canonical(levels: &[WhirCascadeLevelProofExt10]) -> bool {
    levels.iter().all(|cl| {
        cl.ood_evals.iter().copied().all(ext10_is_canonical)
            && cl
                .lockstep_sc
                .iter()
                .all(|r| r.iter().copied().all(ext10_is_canonical))
            && cl.opened_fibers.iter().copied().all(ext10_is_canonical)
    })
}

fn validate_receipt_canonical_invariants(receipt: &Full24LayerQwen35Receipt) -> Result<(), String> {
    if !receipt.range_d1b_proofs.iter().all(d1b_proof_is_canonical)
        || !receipt.lut_d1b_proofs.iter().all(d1b_proof_is_canonical)
    {
        return Err("non-canonical Ext10 limb in D1b proof".into());
    }
    if !receipt
        .weight_matmul_proofs
        .iter()
        .all(|w| blinded_einsum_is_canonical(&w.prf) && ext10_is_canonical(w.weight_at_r))
        || !receipt
            .pub_ind_proofs
            .iter()
            .all(blinded_einsum_is_canonical)
        || !receipt
            .sec_sec_proofs
            .iter()
            .all(|s| blinded_einsum_is_canonical(&s.prf) && ext10_is_canonical(s.left_at_r))
        || !receipt
            .linear_point_evals
            .iter()
            .copied()
            .all(ext10_is_canonical)
    {
        return Err("non-canonical Ext10 limb in sumcheck / linear evals".into());
    }
    let wp = &receipt.weight_whir_proof;
    if !ext10_is_canonical(wp.u_eval_at_zeta)
        || !ext10_is_canonical(wp.u_prox_at_zeta)
        || !wp
            .row_sc_rounds
            .iter()
            .chain(wp.col_sc_rounds.iter())
            .all(|r| r.iter().copied().all(ext10_is_canonical))
        || !cascade_levels_canonical(&wp.cascade_levels)
        || !wp.final_poly.iter().copied().all(ext10_is_canonical)
    {
        return Err("non-canonical Ext10 limb in PublicWeightOpeningProof24L".into());
    }
    let op = &receipt.online_whir_proof;
    if op.final_lockstep_sc != vec![[Ext10::ZERO; 3]] {
        return Err(
            "non-zero reserved final_lockstep_sc in online WhirBatchOpeningProofExt10".into(),
        );
    }
    if !op.matrix_parts.iter().all(|mp| {
        ext10_is_canonical(mp.gmask_sum)
            && mp.z_gm_masks.iter().copied().all(ext10_is_canonical)
            && mp
                .row_sc_rounds
                .iter()
                .all(|r| r.iter().copied().all(ext10_is_canonical))
            && ext10_is_canonical(mp.m_eval)
            && ext10_is_canonical(mp.u_eval_at_zeta)
            && ext10_is_canonical(mp.p_gm_hat_at_zeta)
            && ext10_is_canonical(mp.u_prox_at_zeta)
    }) || op.s0_joint_col_vals.iter().any(|&x| x >= P_U32)
        || !op
            .shared_coeff_rounds
            .iter()
            .all(|r| r.iter().copied().all(ext10_is_canonical))
        || !cascade_levels_canonical(&op.cascade_levels)
        || !op.final_poly.iter().copied().all(ext10_is_canonical)
    {
        return Err("non-canonical limb in online WhirBatchOpeningProofExt10".into());
    }
    Ok(())
}

/// Compute the deterministic integer-millibit Composed Soundness Summary (`[CDHZ25]` / `[DKT26]`)
/// for the canonical 24-layer Qwen3.5 receipt parameters.
pub fn canonical_full_24l_soundness_summary() -> Full24LSoundnessSummary {
    let range_plans = canonical_range_bucket_plans();
    let range_dims: Vec<(usize, usize)> = range_plans.iter().map(|p| (p.m_wit, p.m_tab)).collect();
    let lut_dims_and_cols = [
        (23usize, 15usize, 2usize),
        (19, 15, 2),
        (15, 15, 2),
        (15, 15, 2),
        (17, 17, 5),
    ];
    let gm_specs = all_gmask_specs_24l();
    let es_rounds: Vec<usize> = gm_specs.iter().map(|s| s.num_rounds).collect();
    compute_full_24l_composed_soundness(
        &range_dims,
        &lut_dims_and_cols,
        &es_rounds,
        21,
        336,
        FULL_24L_EXPECTED_INTERACTIVE_ROUNDS,
    )
}

/// Standalone Fail-Closed Verifier for `Full24LayerQwen35Receipt` (`0` witness access, `< 150 ms` target!),
/// enforcing `rbr_bits >= 265_000`, `qrom_work_bits >= 128_000`, `classical_work_bits >= 190_000`,
/// `k < 512` interactive rounds, and `q_V + k <= 32_768` verifier oracle budget!
pub fn verify_full_24l_qwen35_receipt(
    expected_model_root: &WeightModelRoot24L,
    expected_prompt_tokens: &[u32; FULL_24L_SEQ_LEN],
    receipt: &Full24LayerQwen35Receipt,
) -> Result<(), String> {
    if &receipt.model_root != expected_model_root {
        return Err("WeightModelRoot24L mismatch".into());
    }
    if &receipt.prompt_tokens != expected_prompt_tokens {
        return Err("prompt_tokens mismatch".into());
    }
    if receipt.model_root.max_row_l1 > MAX_ALLOWED_ROW_L1
        || receipt.model_root.max_conv_l1 > MAX_ALLOWED_CONV_L1
        || receipt.model_root.max_gain_abs > MAX_ALLOWED_GAIN_ABS
        || receipt.model_root.max_gdn_qk_gain > MAX_ALLOWED_GDN_QK_GAIN
        || receipt.model_root.max_scalar_abs > MAX_ALLOWED_SCALAR_ABS
    {
        return Err("WeightModelRoot24L L1 wrap-freedom bounds exceeded".into());
    }
    validate_receipt_canonical_invariants(receipt)?;
    for &tid in expected_prompt_tokens {
        if (tid as usize) >= QWEN_DEFINED_TOKENS {
            return Err("prompt token ID out of QwenBpeRom defined range".into());
        }
    }
    if (receipt.emitted_next_token_id as usize) >= VOCAB_SIZE {
        return Err("emitted_next_token_id out of vocab_size".into());
    }
    if !(-30_000..30_000).contains(&receipt.claimed_max_logit) {
        return Err("claimed_max_logit out of [-30000, 30000)".into());
    }

    let luts = public_luts_24l();
    let range_plans = canonical_range_bucket_plans();
    if receipt.range_d1b_proofs.len() != range_plans.len() {
        return Err("range_d1b_proofs count mismatch".into());
    }
    if receipt.weight_matmul_proofs.len() != 19
        || receipt.pub_ind_proofs.len() != 16
        || receipt.sec_sec_proofs.len() != 29
    {
        return Err("subproof vector count mismatch".into());
    }

    let d1b_cnt = receipt.d1b_eval_count as usize;
    let init_cnt = receipt.init_eval_count as usize;
    if d1b_cnt + init_cnt > receipt.linear_point_evals.len() {
        return Err("linear_point_evals segment overflow".into());
    }
    let d1b_slice = &receipt.linear_point_evals[..d1b_cnt];
    let init_slice = &receipt.linear_point_evals[d1b_cnt..d1b_cnt + init_cnt];
    let term_slice = &receipt.linear_point_evals[d1b_cnt + init_cnt..];

    let shapes = online_shapes_24l(range_plans.len());
    let pub_w_shape = PublicWeightWhirShape24L::canonical_24l();
    let gm_specs = all_gmask_specs_24l();
    let gm_limb_ids = M2D_GM_LIMBS;

    let mut tr = Ext10Transcript::new(b"QW35-FULL24L-AUDIT-EXT10-V2");
    receipt.model_root.absorb_into(&mut tr);
    for (i, &t) in receipt.prompt_tokens.iter().enumerate() {
        tr.absorb_u32(b"tok_in", (i as u32) ^ (t << 5));
        tr.absorb_u32(b"tok_id", t);
    }
    tr.absorb_u32(b"tok_out", receipt.emitted_next_token_id);
    tr.absorb_u32(b"max_logit", receipt.claimed_max_logit as u32);
    tr.absorb_nonce32(b"onl_nonce", &receipt.online_tree_nonce);
    tr.absorb_digest50(b"onl_root", &receipt.online_joint_root);

    // Step A & B: Verify lockstep 13-Tree `D1b` LogUp-GKR:
    let mut d1b_specs: Vec<D1bVerifierSpec<'_>> = Vec::with_capacity(range_plans.len() + 5);
    let mut d1b_prf_refs: Vec<&D1bRangeExt10Proof> = Vec::with_capacity(range_plans.len() + 5);
    for (pl, prf) in range_plans.iter().zip(receipt.range_d1b_proofs.iter()) {
        d1b_specs.push(D1bVerifierSpec::Range {
            m_wit: pl.m_wit,
            m_tab: pl.m_tab,
        });
        d1b_prf_refs.push(prf);
    }
    let lut_specs = [
        D1bVerifierSpec::TuplePublic {
            m_wit: 23,
            m_tab: 15,
            pub_cols: vec![&luts.silu_x_bb, &luts.silu_y_bb],
        },
        D1bVerifierSpec::TuplePublic {
            m_wit: 19,
            m_tab: 15,
            pub_cols: vec![&luts.sig_x_bb, &luts.sig_y_bb],
        },
        D1bVerifierSpec::TuplePublic {
            m_wit: 15,
            m_tab: 15,
            pub_cols: vec![&luts.sp_x_bb, &luts.sp_y_bb],
        },
        D1bVerifierSpec::TuplePublic {
            m_wit: 15,
            m_tab: 15,
            pub_cols: vec![&luts.expneg_u_bb, &luts.expneg_y_bb],
        },
        D1bVerifierSpec::TuplePublic {
            m_wit: 17,
            m_tab: 17,
            pub_cols: vec![
                &luts.rsqrt_norm_cols[0],
                &luts.rsqrt_norm_cols[1],
                &luts.rsqrt_norm_cols[2],
                &luts.rsqrt_norm_cols[3],
                &luts.rsqrt_norm_cols[4],
            ],
        },
    ];
    d1b_specs.extend(lut_specs);
    for prf in &receipt.lut_d1b_proofs {
        d1b_prf_refs.push(prf);
    }
    let (tup_betas, mut all_z_leaves) =
        verify_d1b_lockstep_batch_ext10(&d1b_specs, &d1b_prf_refs, &mut tr)?;
    let lut_z_vec = all_z_leaves.split_off(range_plans.len());
    let range_z_leaves = all_z_leaves;
    let [z_silu, z_sig, z_sp, z_en, z_rsq]: [Vec<Ext10>; 5] = lut_z_vec.try_into().ok().unwrap();
    let [beta_silu, beta_sig, beta_sp, beta_en, beta_rsq]: [Ext10; 5] =
        tup_betas.try_into().ok().unwrap();

    let mut online_claims: [Vec<JointLinearClaimExt10>; 4] =
        [Vec::new(), Vec::new(), Vec::new(), Vec::new()];
    let mut weight_claims: Vec<PublicWeightClaim24L> = Vec::with_capacity(32);

    let mut d1b_cur = 0usize;
    let next_d1b_ev = |cur: &mut usize| -> Result<Ext10, String> {
        if *cur >= d1b_slice.len() {
            return Err("d1b_slice underflow".into());
        }
        let v = d1b_slice[*cur];
        *cur += 1;
        Ok(v)
    };
    let pull_d1b_eval = |mat_id: usize,
                         st: usize,
                         pt: Vec<Ext10>,
                         cur: &mut usize,
                         onl_cl: &mut [Vec<JointLinearClaimExt10>; 4]|
     -> Result<Ext10, String> {
        let v = next_d1b_ev(cur)?;
        onl_cl[mat_id].push(JointLinearClaimExt10::point_eval(st, pt, v));
        Ok(v)
    };

    for (b_idx, ((pl, prf), z_leaf)) in range_plans
        .iter()
        .zip(receipt.range_d1b_proofs.iter())
        .zip(range_z_leaves.iter())
        .enumerate()
    {
        online_claims[2].push(JointLinearClaimExt10::point_eval(
            M2D_RANGE_MULT_BASE + b_idx,
            z_leaf[..pl.m_tab].to_vec(),
            prf.mult_leaf_eval,
        ));
        let mut by_mat: [Vec<LinearTermExt10>; 4] =
            [Vec::new(), Vec::new(), Vec::new(), Vec::new()];
        let mut const_sum = Ext10::ZERO;
        for sl in &pl.slices {
            let prefix = sl.base_cell >> sl.m_vars;
            let mut pref_ev = Ext10::ONE;
            for (b, &zb) in z_leaf[sl.m_vars..pl.m_wit].iter().enumerate() {
                let bit = (prefix >> b) & 1;
                pref_ev = pref_ev.mul(if bit == 1 { zb } else { Ext10::ONE.sub(zb) });
            }
            const_sum = const_sum.add(pref_ev.scale_bb(sl.add_const_bb));
            by_mat[sl.mat_id].push(LinearTermExt10::PointEval {
                subtable: sl.subtable,
                point: z_leaf[..sl.m_vars].to_vec(),
                weight: pref_ev,
            });
        }
        let mut total_ev = const_sum;
        for m_id in 0..4 {
            if !by_mat[m_id].is_empty() {
                let mv = next_d1b_ev(&mut d1b_cur)?;
                total_ev = total_ev.add(mv);
                online_claims[m_id].push(JointLinearClaimExt10 {
                    terms: std::mem::take(&mut by_mat[m_id]),
                    rhs: mv,
                });
            }
        }
        if total_ev != prf.rem_leaf_eval {
            return Err("virtual range D1b rem_leaf_eval sum mismatch".into());
        }
    }

    online_claims[2].push(JointLinearClaimExt10::point_eval(
        M2D_MULT_SILU,
        z_silu[..15].to_vec(),
        receipt.lut_d1b_proofs[0].mult_leaf_eval,
    ));
    online_claims[2].push(JointLinearClaimExt10::point_eval(
        M2D_MULT_SIG,
        z_sig[..15].to_vec(),
        receipt.lut_d1b_proofs[1].mult_leaf_eval,
    ));
    online_claims[2].push(JointLinearClaimExt10::point_eval(
        M2D_MULT_SP,
        z_sp[..15].to_vec(),
        receipt.lut_d1b_proofs[2].mult_leaf_eval,
    ));
    online_claims[2].push(JointLinearClaimExt10::point_eval(
        M2D_MULT_EXPNEG,
        z_en[..15].to_vec(),
        receipt.lut_d1b_proofs[3].mult_leaf_eval,
    ));
    online_claims[2].push(JointLinearClaimExt10::point_eval(
        M2D_MULT_RSQRT,
        z_rsq[..17].to_vec(),
        receipt.lut_d1b_proofs[4].mult_leaf_eval,
    ));

    {
        let c_x = pull_d1b_eval(
            0,
            M0_CONV_PRE,
            z_silu[..22].to_vec(),
            &mut d1b_cur,
            &mut online_claims,
        )?;
        let c_y = pull_d1b_eval(
            0,
            M0_CONV_SILU,
            z_silu[..22].to_vec(),
            &mut d1b_cur,
            &mut online_claims,
        )?;
        let m_x = pull_d1b_eval(
            2,
            M2_MLP_GATE,
            z_silu[..21].to_vec(),
            &mut d1b_cur,
            &mut online_claims,
        )?;
        let m_y = pull_d1b_eval(
            2,
            M2_GATE_SILU,
            z_silu[..21].to_vec(),
            &mut d1b_cur,
            &mut online_claims,
        )?;
        let z_x = pull_d1b_eval(
            0,
            M0_Z_PROJ,
            z_silu[..20].to_vec(),
            &mut d1b_cur,
            &mut online_claims,
        )?;
        let z_y = pull_d1b_eval(
            0,
            M0_Z_SILU,
            z_silu[..20].to_vec(),
            &mut d1b_cur,
            &mut online_claims,
        )?;
        let p0 = Ext10::ONE.sub(z_silu[22]);
        let p1 = z_silu[22].mul(Ext10::ONE.sub(z_silu[21]));
        let p2 = z_silu[22].mul(z_silu[21]).mul(Ext10::ONE.sub(z_silu[20]));
        let wx = p0.mul(c_x).add(p1.mul(m_x)).add(p2.mul(z_x));
        let wy = p0.mul(c_y).add(p1.mul(m_y)).add(p2.mul(z_y));
        if wx.add(beta_silu.mul(wy)) != receipt.lut_d1b_proofs[0].rem_leaf_eval {
            return Err("SiLU virtual LUT leaf weld failed".into());
        }
    }
    {
        let g_x = pull_d1b_eval(
            1,
            M1_GATE,
            z_sig[..18].to_vec(),
            &mut d1b_cur,
            &mut online_claims,
        )?;
        let g_y = pull_d1b_eval(
            1,
            M1_SIG_GATE,
            z_sig[..18].to_vec(),
            &mut d1b_cur,
            &mut online_claims,
        )?;
        let b_x = pull_d1b_eval(
            0,
            M0_B_PROJ,
            z_sig[..13].to_vec(),
            &mut d1b_cur,
            &mut online_claims,
        )?;
        let b_y = pull_d1b_eval(
            0,
            M0_BETA_Q10,
            z_sig[..13].to_vec(),
            &mut d1b_cur,
            &mut online_claims,
        )?;
        let p0 = Ext10::ONE.sub(z_sig[18]);
        let mut p1 = z_sig[18];
        for &zb in &z_sig[13..18] {
            p1 = p1.mul(Ext10::ONE.sub(zb));
        }
        let pad_ind = Ext10::ONE.sub(eval_lt_const_mle(&z_sig, (1 << 18) + (1 << 13)));
        let wx = p0.mul(g_x).add(p1.mul(b_x));
        let wy = p0.mul(g_y).add(p1.mul(b_y)).add(pad_ind.scale_bb(512));
        if wx.add(beta_sig.mul(wy)) != receipt.lut_d1b_proofs[1].rem_leaf_eval {
            return Err("Sigmoid virtual LUT leaf weld failed".into());
        }
    }
    {
        let s_x = pull_d1b_eval(
            0,
            M0_SP_IN,
            z_sp[..13].to_vec(),
            &mut d1b_cur,
            &mut online_claims,
        )?;
        let s_y = pull_d1b_eval(
            0,
            M0_SP_Q8,
            z_sp[..13].to_vec(),
            &mut d1b_cur,
            &mut online_claims,
        )?;
        let p0 = Ext10::ONE.sub(z_sp[13]).mul(Ext10::ONE.sub(z_sp[14]));
        let pad_ind = Ext10::ONE.sub(p0);
        let wx = p0.mul(s_x);
        let wy = p0.mul(s_y).add(pad_ind.scale_bb(luts.sp_y_bb[16_384]));
        if wx.add(beta_sp.mul(wy)) != receipt.lut_d1b_proofs[2].rem_leaf_eval {
            return Err("Softplus virtual LUT leaf weld failed".into());
        }
    }
    {
        let u_x = pull_d1b_eval(
            1,
            M1_U_SM,
            z_en[..14].to_vec(),
            &mut d1b_cur,
            &mut online_claims,
        )?;
        let u_y = pull_d1b_eval(
            1,
            M1_E_SM_RAW,
            z_en[..14].to_vec(),
            &mut d1b_cur,
            &mut online_claims,
        )?;
        let g_x = pull_d1b_eval(
            0,
            M0_G_EXP,
            z_en[..13].to_vec(),
            &mut d1b_cur,
            &mut online_claims,
        )?;
        let g_y = pull_d1b_eval(
            0,
            M0_ALPHA_Q12,
            z_en[..13].to_vec(),
            &mut d1b_cur,
            &mut online_claims,
        )?;
        let p0 = Ext10::ONE.sub(z_en[14]);
        let p1 = z_en[14].mul(Ext10::ONE.sub(z_en[13]));
        let pad_ind = z_en[14].mul(z_en[13]);
        let wx = p0.mul(u_x).add(p1.mul(g_x));
        let wy = p0.mul(u_y).add(p1.mul(g_y)).add(pad_ind.scale_bb(4096));
        if wx.add(beta_en.mul(wy)) != receipt.lut_d1b_proofs[3].rem_leaf_eval {
            return Err("ExpNeg virtual LUT leaf weld failed".into());
        }
    }
    {
        let rsq_srcs = [
            (1usize, 0usize, 1usize << 14),
            (2usize, 1usize << 14, 1usize << 11),
            (0usize, (1usize << 14) + (1usize << 11), 1usize << 10),
        ];
        let col_offs = [RGRP_POW4, RGRP_POW2, RGRP_HPOW2, RGRP_UMS, RGRP_RMLUT];
        let mut terms = Vec::with_capacity(15);
        let mut bp = Ext10::ONE;
        for &co in &col_offs {
            for &(grp, dst_off, len) in &rsq_srcs {
                let mv = len.trailing_zeros() as usize;
                let prefix = dst_off >> mv;
                let mut pref = bp;
                for (b, &zb) in z_rsq[mv..17].iter().enumerate() {
                    let bit = (prefix >> b) & 1;
                    pref = pref.mul(if bit == 1 { zb } else { Ext10::ONE.sub(zb) });
                }
                terms.push(LinearTermExt10::PointEval {
                    subtable: grp * RGRP_STRIDE + co,
                    point: z_rsq[..mv].to_vec(),
                    weight: pref,
                });
            }
            bp = bp.mul(beta_rsq);
        }
        let used = (1usize << 14) + (1usize << 11) + (1usize << 10);
        let pad_ind = Ext10::ONE.sub(eval_lt_const_mle(&z_rsq, used));
        online_claims[3].push(JointLinearClaimExt10 {
            terms,
            rhs: receipt.lut_d1b_proofs[4]
                .rem_leaf_eval
                .sub(beta_rsq.mul(pad_ind)),
        });
    }
    if d1b_cur != d1b_slice.len() {
        return Err("unused d1b_slice entries".into());
    }
    tr.absorb_ext10_slice(b"d1b_weld_evs", d1b_slice);

    // Clone `z_tr` at post-`D1b` state & replay lockstep 64-job `BlindedEinSumExt10` transcript!
    let mut z_tr = tr.clone();
    let base_z_oracle = z_tr.oracle_calls();
    tr.record_parallel_squeeze_turn(0);

    let mut all_64_prfs: Vec<&BlindedEinSumExt10Proof> = Vec::with_capacity(64);
    for wp in &receipt.weight_matmul_proofs {
        all_64_prfs.push(&wp.prf);
    }
    for ip in &receipt.pub_ind_proofs {
        all_64_prfs.push(ip);
    }
    for sp in &receipt.sec_sec_proofs {
        all_64_prfs.push(&sp.prf);
    }
    let pre_einsum = replay_lockstep_einsum_transcript_ext10(init_slice, &all_64_prfs, &mut tr);
    let mut ein_cur = 0usize;

    let mut init_cur = 0usize;
    let mut term_cur = 0usize;
    let next_init_raw = |cur: &mut usize| -> Result<Ext10, String> {
        if *cur >= init_slice.len() {
            return Err("init_slice underflow".into());
        }
        let v = init_slice[*cur];
        *cur += 1;
        Ok(v)
    };
    let next_term_raw = |cur: &mut usize| -> Result<Ext10, String> {
        if *cur >= term_slice.len() {
            return Err("term_slice underflow".into());
        }
        let v = term_slice[*cur];
        *cur += 1;
        Ok(v)
    };
    let pull_init_eval = |mat_id: usize,
                          st: usize,
                          pt: Vec<Ext10>,
                          cur: &mut usize,
                          onl_cl: &mut [Vec<JointLinearClaimExt10>; 4]|
     -> Result<Ext10, String> {
        let v = next_init_raw(cur)?;
        onl_cl[mat_id].push(JointLinearClaimExt10::point_eval(st, pt, v));
        Ok(v)
    };
    let pull_term_eval = |mat_id: usize,
                          st: usize,
                          pt: Vec<Ext10>,
                          cur: &mut usize,
                          onl_cl: &mut [Vec<JointLinearClaimExt10>; 4]|
     -> Result<Ext10, String> {
        let v = next_term_raw(cur)?;
        onl_cl[mat_id].push(JointLinearClaimExt10::point_eval(st, pt, v));
        Ok(v)
    };

    let check_ein = |claim: Ext10,
                     mu_s: usize,
                     kappa: usize,
                     z_s: &[Ext10],
                     prf: &BlindedEinSumExt10Proof,
                     ec: &mut usize|
     -> Result<(Ext10, Vec<Ext10>, Ext10), String> {
        let (rho, ref ch) = pre_einsum[*ec];
        *ec += 1;
        let term = verify_precomputed_einsum_ext10(claim, mu_s, kappa, z_s, prf, rho, ch)?;
        Ok((rho, ch.clone(), term))
    };

    // Step C: Verify all `19` `weight_matmul_proofs`:
    let gdn_ln1_slots: Vec<usize> = GDN_LAYER_INDICES.to_vec();
    let gqa_ln1_slots: Vec<usize> = GQA_LAYER_INDICES.to_vec();
    let mlp_ln2_slots: Vec<usize> = (0..NUM_LAYERS).map(|l| 32 + l).collect();
    #[allow(clippy::type_complexity)]
    let mm_jobs: [(
        &str,
        usize,
        usize,
        Option<&[usize]>,
        usize,
        usize,
        usize,
        usize,
        usize,
        usize,
        usize,
        u32,
        usize,
        usize,
    ); 13] = [
        (
            "wm_gdn_qkv",
            3,
            RGRP_YOUT,
            Some(&gdn_ln1_slots),
            WST_GDN_QKV,
            0,
            M0_QKV,
            M0_REM_QKV,
            10,
            13,
            5,
            512,
            GDN_QKV_DIM,
            NUM_GDN_LAYERS,
        ),
        (
            "wm_gdn_z",
            3,
            RGRP_YOUT,
            Some(&gdn_ln1_slots),
            WST_GDN_Z,
            0,
            M0_Z_PROJ,
            M0_REM_Z,
            10,
            11,
            5,
            512,
            2048,
            NUM_GDN_LAYERS,
        ),
        (
            "wm_gdn_b",
            3,
            RGRP_YOUT,
            Some(&gdn_ln1_slots),
            WST_GDN_B,
            0,
            M0_B_PROJ,
            M0_REM_B,
            10,
            4,
            5,
            512,
            16,
            NUM_GDN_LAYERS,
        ),
        (
            "wm_gdn_a",
            3,
            RGRP_YOUT,
            Some(&gdn_ln1_slots),
            WST_GDN_A,
            0,
            M0_A_PROJ,
            M0_REM_A,
            10,
            4,
            5,
            512,
            16,
            NUM_GDN_LAYERS,
        ),
        (
            "wm_gdn_out",
            0,
            M0_GATED,
            None,
            WST_GDN_OUT,
            0,
            M0_ATTN_OUT,
            M0_REM_OUT,
            11,
            10,
            5,
            64,
            1024,
            NUM_GDN_LAYERS,
        ),
        (
            "wm_gqa_q",
            3,
            RGRP_YOUT,
            Some(&gqa_ln1_slots),
            WST_GQA_Q,
            1,
            M1_Q_RAW,
            M1_REM_Q,
            10,
            11,
            3,
            512,
            2048,
            NUM_GQA_LAYERS,
        ),
        (
            "wm_gqa_gate",
            3,
            RGRP_YOUT,
            Some(&gqa_ln1_slots),
            WST_GQA_GATE,
            1,
            M1_GATE,
            M1_REM_GATE,
            10,
            11,
            3,
            512,
            2048,
            NUM_GQA_LAYERS,
        ),
        (
            "wm_gqa_k",
            3,
            RGRP_YOUT,
            Some(&gqa_ln1_slots),
            WST_GQA_K,
            1,
            M1_K_RAW,
            M1_REM_K,
            10,
            9,
            3,
            512,
            512,
            NUM_GQA_LAYERS,
        ),
        (
            "wm_gqa_v",
            3,
            RGRP_YOUT,
            Some(&gqa_ln1_slots),
            WST_GQA_V,
            1,
            M1_V_PROJ,
            M1_REM_V,
            10,
            9,
            3,
            512,
            512,
            NUM_GQA_LAYERS,
        ),
        (
            "wm_gqa_o",
            1,
            M1_AO_G,
            None,
            WST_GQA_O,
            1,
            M1_ATTN_OUT,
            M1_REM_OUT,
            11,
            10,
            3,
            64,
            1024,
            NUM_GQA_LAYERS,
        ),
        (
            "wm_mlp_gate",
            3,
            RGRP_YOUT,
            Some(&mlp_ln2_slots),
            WST_MLP_GATE,
            2,
            M2_MLP_GATE,
            M2_REM_GATE,
            10,
            12,
            5,
            512,
            D_FF,
            NUM_LAYERS,
        ),
        (
            "wm_mlp_up",
            3,
            RGRP_YOUT,
            Some(&mlp_ln2_slots),
            WST_MLP_UP,
            2,
            M2_MLP_UP,
            M2_REM_UP,
            10,
            12,
            5,
            512,
            D_FF,
            NUM_LAYERS,
        ),
        (
            "wm_mlp_down",
            2,
            M2_SWIGLU,
            None,
            WST_MLP_DOWN,
            2,
            M2_MLP_OUT,
            M2_REM_MLPOUT,
            12,
            10,
            5,
            32,
            1024,
            NUM_LAYERS,
        ),
    ];

    for (
        wm_idx,
        &(
            spec,
            x_mat,
            x_st,
            x_lmap,
            wst,
            y_mat,
            y_st,
            rem_st,
            log_d,
            log_j,
            log_l,
            out_div,
            j_bound,
            l_bound,
        ),
    ) in mm_jobs.iter().enumerate()
    {
        let wp = &receipt.weight_matmul_proofs[wm_idx];
        let z_j = z_tr.squeeze_ext10_vec(b"mm_zj", log_j, true);
        let z_t = z_tr.squeeze_ext10_vec(b"mm_zt", LOG_SEQ, true);
        let z_l = z_tr.squeeze_ext10_vec(b"mm_zl", log_l, true);
        let y_pt = concat_pts(&[&z_j, &z_t, &z_l]);
        let y_ev = pull_init_eval(y_mat, y_st, y_pt.clone(), &mut init_cur, &mut online_claims)?;
        let r_ev = pull_init_eval(y_mat, rem_st, y_pt, &mut init_cur, &mut online_claims)?;
        let act = eval_lt_const_mle(&z_j, j_bound).mul(eval_lt_const_mle(&z_l, l_bound));
        let claim = y_ev
            .scale_bb(out_div)
            .add(r_ev)
            .sub(act.scale_bb(out_div / 2));

        let (rho, ch, term) = check_ein(claim, log_l, log_d, &z_l, &wp.prf, &mut ein_cur)?;
        let (r_l, r_d) = (&ch[..log_l], &ch[log_l..]);
        weight_claims.push(PublicWeightClaim24L::point_eval(
            wst,
            concat_pts(&[r_d, &z_j, r_l]),
            wp.weight_at_r,
        ));
        let (w_sum, w_at) = GMaskExt10::build_spec_weights(&gm_specs, spec, &ch);
        online_claims[2].push(JointLinearClaimExt10::gmask_sum_claim(
            gm_limb_ids,
            &w_sum,
            wp.prf.gmask_sum,
        ));
        let scale_x = eq_mle_ext10(&z_l, r_l).mul(wp.weight_at_r);

        if let Some(slot_map) = x_lmap {
            let x_val = next_term_raw(&mut term_cur)?;
            let eq_rl = build_eq_table_lsb_ext10(r_l);
            let mut x_terms = Vec::with_capacity(slot_map.len());
            for (li, &slot) in slot_map.iter().enumerate() {
                x_terms.push(LinearTermExt10::PointEval {
                    subtable: RGRP_YOUT,
                    point: concat_pts(&[r_d, &z_t, &bits_to_ext10(slot, 6)]),
                    weight: eq_rl[li],
                });
            }
            online_claims[3].push(JointLinearClaimExt10 {
                terms: x_terms,
                rhs: x_val,
            });
            online_claims[2].push(JointLinearClaimExt10::hvzk_terminal_weld(
                Vec::new(),
                gm_limb_ids,
                &w_at,
                rho,
                term.sub(scale_x.mul(x_val)),
            ));
        } else if x_mat == 2 {
            online_claims[2].push(JointLinearClaimExt10::hvzk_terminal_weld(
                vec![LinearTermExt10::PointEval {
                    subtable: x_st,
                    point: concat_pts(&[r_d, &z_t, r_l]),
                    weight: scale_x,
                }],
                gm_limb_ids,
                &w_at,
                rho,
                term,
            ));
        } else {
            let xv = pull_term_eval(
                x_mat,
                x_st,
                concat_pts(&[r_d, &z_t, r_l]),
                &mut term_cur,
                &mut online_claims,
            )?;
            online_claims[2].push(JointLinearClaimExt10::hvzk_terminal_weld(
                Vec::new(),
                gm_limb_ids,
                &w_at,
                rho,
                term.sub(scale_x.mul(xv)),
            ));
        }
    }

    // `wm_gdn_conv`:
    {
        let wp = &receipt.weight_matmul_proofs[13];
        let z_c = z_tr.squeeze_ext10_vec(b"conv_zc", 13, true);
        let z_t = z_tr.squeeze_ext10_vec(b"conv_zt", 4, true);
        let z_g = z_tr.squeeze_ext10_vec(b"conv_zg", 5, true);
        let pt_ctg = concat_pts(&[&z_c, &z_t, &z_g]);
        let cp_ev = pull_init_eval(
            0,
            M0_CONV_PRE,
            pt_ctg.clone(),
            &mut init_cur,
            &mut online_claims,
        )?;
        let rc_ev = pull_init_eval(0, M0_REM_CONV, pt_ctg, &mut init_cur, &mut online_claims)?;
        let act = eval_lt_const_mle(&z_c, GDN_QKV_DIM).mul(eval_lt_const_mle(&z_g, NUM_GDN_LAYERS));
        let claim = cp_ev.scale_bb(512).add(rc_ev).sub(act.scale_bb(256));
        let z_cg = concat_pts(&[&z_c, &z_g]);
        let (rho, ch, term) = check_ein(claim, 18, 2, &z_cg, &wp.prf, &mut ein_cur)?;
        let (r_c, r_g, r_kw) = (&ch[..13], &ch[13..18], &ch[18..20]);
        weight_claims.push(PublicWeightClaim24L::point_eval(
            WST_GDN_CONV,
            concat_pts(&[r_kw, r_c, r_g]),
            wp.weight_at_r,
        ));
        let l_at_r = next_term_raw(&mut term_cur)?;
        let eq_t = build_eq_table_lsb_ext10(&z_t);
        let eq_kw = build_eq_table_lsb_ext10(r_kw);
        let mut s_terms = Vec::with_capacity(16);
        for s in 0..16 {
            let mut wt = Ext10::ZERO;
            for kw in 0..4 {
                if s + 3 >= kw && s + 3 - kw < 16 {
                    wt = wt.add(eq_kw[kw].mul(eq_t[s + 3 - kw]));
                }
            }
            s_terms.push(LinearTermExt10::PointEval {
                subtable: M0_QKV,
                point: concat_pts(&[r_c, &bits_to_ext10(s, 4), r_g]),
                weight: wt,
            });
        }
        online_claims[0].push(JointLinearClaimExt10 {
            terms: s_terms,
            rhs: l_at_r,
        });
        let (w_sum, w_at) = GMaskExt10::build_spec_weights(&gm_specs, "wm_gdn_conv", &ch);
        online_claims[2].push(JointLinearClaimExt10::gmask_sum_claim(
            gm_limb_ids,
            &w_sum,
            wp.prf.gmask_sum,
        ));
        online_claims[2].push(JointLinearClaimExt10::hvzk_terminal_weld(
            Vec::new(),
            gm_limb_ids,
            &w_at,
            rho,
            term.sub(
                eq_mle_ext10(&z_cg, &ch[..18])
                    .mul(l_at_r)
                    .mul(wp.weight_at_r),
            ),
        ));
    }

    // `wm_gdn_sp_alog`:
    {
        let wp = &receipt.weight_matmul_proofs[14];
        let z_h = z_tr.squeeze_ext10_vec(b"spa_zh", 4, true);
        let z_t = z_tr.squeeze_ext10_vec(b"spa_zt", 4, true);
        let z_g = z_tr.squeeze_ext10_vec(b"spa_zg", 5, true);
        let pt13 = concat_pts(&[&z_h, &z_t, &z_g]);
        let ge_ev = pull_init_eval(0, M0_G_EXP, pt13.clone(), &mut init_cur, &mut online_claims)?;
        let rg_ev = pull_init_eval(0, M0_REM_GEXP, pt13, &mut init_cur, &mut online_claims)?;
        let claim = ge_ev
            .scale_bb(512)
            .add(rg_ev)
            .sub(eval_lt_const_mle(&z_g, NUM_GDN_LAYERS).scale_bb(256));
        let z_hg = concat_pts(&[&z_h, &z_g]);
        let (rho, ch, term) = check_ein(claim, 9, 0, &z_hg, &wp.prf, &mut ein_cur)?;
        weight_claims.push(PublicWeightClaim24L::point_eval(
            WST_GDN_ALOG,
            ch.clone(),
            wp.weight_at_r,
        ));
        let sp_ev = pull_term_eval(
            0,
            M0_SP_Q8,
            concat_pts(&[&ch[..4], &z_t, &ch[4..9]]),
            &mut term_cur,
            &mut online_claims,
        )?;
        let (w_sum, w_at) = GMaskExt10::build_spec_weights(&gm_specs, "wm_gdn_sp_alog", &ch);
        online_claims[2].push(JointLinearClaimExt10::gmask_sum_claim(
            gm_limb_ids,
            &w_sum,
            wp.prf.gmask_sum,
        ));
        online_claims[2].push(JointLinearClaimExt10::hvzk_terminal_weld(
            Vec::new(),
            gm_limb_ids,
            &w_at,
            rho,
            term.sub(eq_mle_ext10(&z_hg, &ch).mul(sp_ev).mul(wp.weight_at_r)),
        ));
    }

    // `wm_lm_head` + `DIFF_ARGMAX` unique greedy argmax check:
    {
        let wp = &receipt.weight_matmul_proofs[15];
        let z_v = z_tr.squeeze_ext10_vec(b"lmh_zv", 18, true);
        let log_ev = pull_init_eval(2, M2_LOGITS, z_v.clone(), &mut init_cur, &mut online_claims)?;
        let rlog_ev = pull_init_eval(
            2,
            M2_REM_LOGITS,
            z_v.clone(),
            &mut init_cur,
            &mut online_claims,
        )?;
        let darg_ev = pull_init_eval(
            2,
            M2_DIFF_ARGMAX,
            z_v.clone(),
            &mut init_cur,
            &mut online_claims,
        )?;
        let vstar_bits = bits_to_ext10(receipt.emitted_next_token_id as usize, 18);
        let max_bb = Ext10::from_bb(bb_from_i64(receipt.claimed_max_logit as i64));
        online_claims[2].push(JointLinearClaimExt10::point_eval(
            M2_LOGITS, vstar_bits, max_bb,
        ));

        let act_voc = eval_lt_const_mle(&z_v, VOCAB_SIZE);
        let lt_vstar = eval_lt_const_mle(&z_v, receipt.emitted_next_token_id as usize);
        let want_darg = max_bb.mul(act_voc).sub(log_ev).sub(lt_vstar);
        if darg_ev != want_darg {
            return Err("lm_head greedy argmax dominance equation failed".into());
        }

        let unscaled_claim = log_ev.scale_bb(512).add(rlog_ev).sub(act_voc.scale_bb(256));
        let claim = unscaled_claim.scale_bb(INV2_BB);
        let z_half = [Ext10::from_bb(INV2_BB)];
        let (rho, ch, term) = check_ein(claim, 1, 9, &z_half, &wp.prf, &mut ein_cur)?;
        weight_claims.push(PublicWeightClaim24L::point_eval(
            WST_EMBED,
            concat_pts(&[&ch, &z_v]),
            wp.weight_at_r,
        ));
        let t15_s24 = concat_pts(&[&ch, &bits_to_ext10(15, 4), &bits_to_ext10(24, 6)]);
        let x_ev = pull_term_eval(3, RGRP_YOUT, t15_s24, &mut term_cur, &mut online_claims)?;
        let (w_sum, w_at) = GMaskExt10::build_spec_weights(&gm_specs, "wm_lm_head", &ch);
        online_claims[2].push(JointLinearClaimExt10::gmask_sum_claim(
            gm_limb_ids,
            &w_sum,
            wp.prf.gmask_sum,
        ));
        online_claims[2].push(JointLinearClaimExt10::hvzk_terminal_weld(
            Vec::new(),
            gm_limb_ids,
            &w_at,
            rho,
            term.sub(
                eq_mle_ext10(&z_half, &ch[..1])
                    .mul(x_ev)
                    .mul(wp.weight_at_r),
            ),
        ));
    }

    // `wm_rms{0,1,2}_gain`:
    for (g_idx, cfg) in RMS_CFGS.iter().enumerate() {
        let wp = &receipt.weight_matmul_proofs[16 + g_idx];
        let spec = ["wm_rms0_gain", "wm_rms1_gain", "wm_rms2_gain"][g_idx];
        let mf = cfg.log_d + cfg.m_row;
        let b = cfg.grp * RGRP_STRIDE;
        let z_full = z_tr.squeeze_ext10_vec(b"rmsg_zf", mf, true);
        let y_ev = pull_init_eval(
            3,
            b + RGRP_YOUT,
            z_full.clone(),
            &mut init_cur,
            &mut online_claims,
        )?;
        let ry_ev = pull_init_eval(
            3,
            b + RGRP_RY,
            z_full.clone(),
            &mut init_cur,
            &mut online_claims,
        )?;
        let act = eval_rms_group_act_mle(g_idx, &z_full[cfg.log_d..]);
        let gdiv = cfg.gain_div as u32;
        let claim = y_ev.scale_bb(gdiv).add(ry_ev).sub(act.scale_bb(gdiv / 2));
        let (rho, ch, term) = check_ein(claim, mf, 0, &z_full, &wp.prf, &mut ein_cur)?;
        let w_pt = match g_idx {
            0 => concat_pts(&[&ch[..10], &ch[14..20]]),
            1 => concat_pts(&[&ch[..7], &ch[15..21]]),
            _ => concat_pts(&[&ch[..8], &ch[8..12], &ch[16..19]]),
        };
        weight_claims.push(PublicWeightClaim24L::point_eval(
            cfg.wst_gain,
            w_pt,
            wp.weight_at_r,
        ));
        let u_ev = pull_term_eval(
            3,
            b + RGRP_UQ9,
            ch.clone(),
            &mut term_cur,
            &mut online_claims,
        )?;
        let (w_sum, w_at) = GMaskExt10::build_spec_weights(&gm_specs, spec, &ch);
        online_claims[2].push(JointLinearClaimExt10::gmask_sum_claim(
            gm_limb_ids,
            &w_sum,
            wp.prf.gmask_sum,
        ));
        online_claims[2].push(JointLinearClaimExt10::hvzk_terminal_weld(
            Vec::new(),
            gm_limb_ids,
            &w_at,
            rho,
            term.sub(eq_mle_ext10(&z_full, &ch).mul(u_ev).mul(wp.weight_at_r)),
        ));
    }

    // Step D: Verify all `16` `pub_ind_proofs`:
    let mut pi_idx = 0usize;
    let mut verify_wit_pub = |spec: &str,
                              claim: Ext10,
                              wit_mat: usize,
                              wit_st: usize,
                              wit_pt_map: Option<WitPtMapFn>,
                              eval_pub_fn: &dyn Fn(&[Ext10]) -> Ext10,
                              z_s: Vec<Ext10>,
                              t_cur: &mut usize,
                              ec: &mut usize,
                              onl_cl: &mut [Vec<JointLinearClaimExt10>; 4]|
     -> Result<(Vec<Ext10>, Ext10), String> {
        let prf = &receipt.pub_ind_proofs[pi_idx];
        pi_idx += 1;
        let m = z_s.len();
        let (rho, ch, term) = check_ein(claim, m, 0, &z_s, prf, ec)?;
        let p_at_r = eval_pub_fn(&ch);
        let (w_sum, w_at) = GMaskExt10::build_spec_weights(&gm_specs, spec, &ch);
        onl_cl[2].push(JointLinearClaimExt10::gmask_sum_claim(
            gm_limb_ids,
            &w_sum,
            prf.gmask_sum,
        ));
        let scale = eq_mle_ext10(&z_s, &ch).mul(p_at_r);
        let mapped_pt = wit_pt_map.map_or_else(|| ch.clone(), |f| f(&ch));
        let mut custom_w = Ext10::ZERO;
        if wit_mat == 2 && wit_st < 999 {
            onl_cl[2].push(JointLinearClaimExt10::hvzk_terminal_weld(
                vec![LinearTermExt10::PointEval {
                    subtable: wit_st,
                    point: mapped_pt,
                    weight: scale,
                }],
                gm_limb_ids,
                &w_at,
                rho,
                term,
            ));
        } else if wit_st < 999 {
            let wev = pull_term_eval(wit_mat, wit_st, mapped_pt, t_cur, onl_cl)?;
            onl_cl[2].push(JointLinearClaimExt10::hvzk_terminal_weld(
                Vec::new(),
                gm_limb_ids,
                &w_at,
                rho,
                term.sub(scale.mul(wev)),
            ));
        } else {
            custom_w = next_term_raw(t_cur)?;
            onl_cl[2].push(JointLinearClaimExt10::hvzk_terminal_weld(
                Vec::new(),
                gm_limb_ids,
                &w_at,
                rho,
                term.sub(scale.mul(custom_w)),
            ));
        }
        Ok((ch, custom_w))
    };

    let eval_bad_ge = |ch: &[Ext10]| -> Ext10 {
        Ext10::ONE.sub(
            eval_lt_const_mle(&ch[12..17], NUM_GDN_LAYERS).mul(eval_cmp_ij_mle(
                &ch[4..8],
                &ch[8..12],
                false,
            )),
        )
    };
    let eval_bad_gt = |ch: &[Ext10]| -> Ext10 {
        Ext10::ONE.sub(
            eval_lt_const_mle(&ch[12..17], NUM_GDN_LAYERS).mul(eval_cmp_ij_mle(
                &ch[4..8],
                &ch[8..12],
                true,
            )),
        )
    };
    let z_g1 = z_tr.squeeze_ext10_vec(b"pi_zg1", 17, true);
    verify_wit_pub(
        "pi_gdn_gamma_zc",
        Ext10::ZERO,
        0,
        M0_GAMMA,
        None,
        &eval_bad_ge,
        z_g1,
        &mut term_cur,
        &mut ein_cur,
        &mut online_claims,
    )?;
    let z_g2 = z_tr.squeeze_ext10_vec(b"pi_zg2", 17, true);
    verify_wit_pub(
        "pi_gdn_lwy_slt",
        Ext10::ZERO,
        0,
        M0_L_WY,
        None,
        &eval_bad_gt,
        z_g2,
        &mut term_cur,
        &mut ein_cur,
        &mut online_claims,
    )?;
    let z_g3 = z_tr.squeeze_ext10_vec(b"pi_zg3", 17, true);
    verify_wit_pub(
        "pi_gdn_awy_ut",
        Ext10::ZERO,
        0,
        M0_A_WY,
        None,
        &eval_bad_ge,
        z_g3,
        &mut term_cur,
        &mut ein_cur,
        &mut online_claims,
    )?;

    {
        let b2 = 2 * RGRP_STRIDE;
        let z_rq = z_tr.squeeze_ext10_vec(b"rope_zq", 18, true);
        let qhr_ev = pull_init_eval(1, M1_QH_R, z_rq.clone(), &mut init_cur, &mut online_claims)?;
        let rrq_ev = pull_init_eval(
            1,
            M1_REM_ROPE_Q,
            z_rq.clone(),
            &mut init_cur,
            &mut online_claims,
        )?;
        let cl_qd = next_init_raw(&mut init_cur)?;
        let tot_q = qhr_ev
            .scale_bb(4096)
            .add(rrq_ev)
            .sub(eval_lt_const_mle(&z_rq[15..18], NUM_GQA_LAYERS).scale_bb(2048));
        let cl_qc = tot_q.sub(cl_qd);
        fn map_q18_to_rms(ch: &[Ext10]) -> Vec<Ext10> {
            concat_pts(&[
                &ch[..8],
                &ch[8..11],
                &[Ext10::ZERO],
                &ch[11..15],
                &ch[15..18],
            ])
        }
        fn map_q18_swap_to_rms(ch: &[Ext10]) -> Vec<Ext10> {
            concat_pts(&[
                &ch[..5],
                &[Ext10::ONE.sub(ch[5])],
                &ch[6..8],
                &ch[8..11],
                &[Ext10::ZERO],
                &ch[11..15],
                &ch[15..18],
            ])
        }
        let eval_rdiag18 = |ch: &[Ext10]| -> Ext10 {
            eval_lt_const_mle(&ch[15..18], NUM_GQA_LAYERS).mul(mle_eval_bb_at_ext10(
                &luts.rope_diag_bb,
                &concat_pts(&[&ch[..8], &ch[11..15]]),
            ))
        };
        let eval_rcross18 = |ch: &[Ext10]| -> Ext10 {
            eval_lt_const_mle(&ch[15..18], NUM_GQA_LAYERS).mul(mle_eval_bb_at_ext10(
                &luts.rope_cross_bb,
                &concat_pts(&[&ch[..8], &ch[11..15]]),
            ))
        };
        verify_wit_pub(
            "pi_gqa_rope_q_diag",
            cl_qd,
            3,
            b2 + RGRP_YOUT,
            Some(map_q18_to_rms),
            &eval_rdiag18,
            z_rq.clone(),
            &mut term_cur,
            &mut ein_cur,
            &mut online_claims,
        )?;
        verify_wit_pub(
            "pi_gqa_rope_q_cross",
            cl_qc,
            3,
            b2 + RGRP_YOUT,
            Some(map_q18_swap_to_rms),
            &eval_rcross18,
            z_rq,
            &mut term_cur,
            &mut ein_cur,
            &mut online_claims,
        )?;

        let z_rk = z_tr.squeeze_ext10_vec(b"rope_zk", 16, true);
        let khr_ev = pull_init_eval(1, M1_KH_R, z_rk.clone(), &mut init_cur, &mut online_claims)?;
        let rrk_ev = pull_init_eval(
            1,
            M1_REM_ROPE_K,
            z_rk.clone(),
            &mut init_cur,
            &mut online_claims,
        )?;
        let cl_kd = next_init_raw(&mut init_cur)?;
        let tot_k = khr_ev
            .scale_bb(4096)
            .add(rrk_ev)
            .sub(eval_lt_const_mle(&z_rk[13..16], NUM_GQA_LAYERS).scale_bb(2048));
        let cl_kc = tot_k.sub(cl_kd);
        fn map_k16_to_rms(ch: &[Ext10]) -> Vec<Ext10> {
            concat_pts(&[
                &ch[..8],
                &[ch[8], Ext10::ZERO, Ext10::ZERO, Ext10::ONE],
                &ch[9..13],
                &ch[13..16],
            ])
        }
        fn map_k16_swap_to_rms(ch: &[Ext10]) -> Vec<Ext10> {
            concat_pts(&[
                &ch[..5],
                &[Ext10::ONE.sub(ch[5])],
                &ch[6..8],
                &[ch[8], Ext10::ZERO, Ext10::ZERO, Ext10::ONE],
                &ch[9..13],
                &ch[13..16],
            ])
        }
        let eval_rdiag16 = |ch: &[Ext10]| -> Ext10 {
            eval_lt_const_mle(&ch[13..16], NUM_GQA_LAYERS).mul(mle_eval_bb_at_ext10(
                &luts.rope_diag_bb,
                &concat_pts(&[&ch[..8], &ch[9..13]]),
            ))
        };
        let eval_rcross16 = |ch: &[Ext10]| -> Ext10 {
            eval_lt_const_mle(&ch[13..16], NUM_GQA_LAYERS).mul(mle_eval_bb_at_ext10(
                &luts.rope_cross_bb,
                &concat_pts(&[&ch[..8], &ch[9..13]]),
            ))
        };
        verify_wit_pub(
            "pi_gqa_rope_k_diag",
            cl_kd,
            3,
            b2 + RGRP_YOUT,
            Some(map_k16_to_rms),
            &eval_rdiag16,
            z_rk.clone(),
            &mut term_cur,
            &mut ein_cur,
            &mut online_claims,
        )?;
        verify_wit_pub(
            "pi_gqa_rope_k_cross",
            cl_kc,
            3,
            b2 + RGRP_YOUT,
            Some(map_k16_swap_to_rms),
            &eval_rcross16,
            z_rk,
            &mut term_cur,
            &mut ein_cur,
            &mut online_claims,
        )?;
    }

    {
        let eval_caus = |ch: &[Ext10]| -> Ext10 {
            eval_lt_const_mle(&ch[11..14], NUM_GQA_LAYERS).mul(eval_cmp_ij_mle(
                &ch[4..8],
                &ch[..4],
                false,
            ))
        };
        let eval_non_caus = |ch: &[Ext10]| -> Ext10 { Ext10::ONE.sub(eval_caus(ch)) };
        let zc1 = z_tr.squeeze_ext10_vec(b"gqa_zc1", 14, true);
        verify_wit_pub(
            "pi_gqa_sc_caus",
            Ext10::ZERO,
            1,
            M1_SC_Q8,
            None,
            &eval_non_caus,
            zc1,
            &mut term_cur,
            &mut ein_cur,
            &mut online_claims,
        )?;
        let zc2 = z_tr.squeeze_ext10_vec(b"gqa_zc2", 14, true);
        verify_wit_pub(
            "pi_gqa_sel_caus",
            Ext10::ZERO,
            1,
            M1_SEL_MAX,
            None,
            &eval_non_caus,
            zc2,
            &mut term_cur,
            &mut ein_cur,
            &mut online_claims,
        )?;

        let zc3 = z_tr.squeeze_ext10_vec(b"gqa_zc3", 14, true);
        let usm_ev = pull_init_eval(1, M1_U_SM, zc3.clone(), &mut init_cur, &mut online_claims)?;
        let (ch3, wr3) = verify_wit_pub(
            "pi_gqa_usm_caus",
            usm_ev,
            1,
            999,
            None,
            &eval_caus,
            zc3,
            &mut term_cur,
            &mut ein_cur,
            &mut online_claims,
        )?;
        online_claims[1].push(JointLinearClaimExt10 {
            terms: vec![
                LinearTermExt10::PointEval {
                    subtable: M1_M_MAX,
                    point: ch3[4..].to_vec(),
                    weight: Ext10::ONE,
                },
                LinearTermExt10::PointEval {
                    subtable: M1_SC_Q8,
                    point: ch3,
                    weight: Ext10::ONE.neg(),
                },
            ],
            rhs: wr3,
        });

        let zc4 = z_tr.squeeze_ext10_vec(b"gqa_zc4", 14, true);
        let esm_ev = pull_init_eval(1, M1_E_SM, zc4.clone(), &mut init_cur, &mut online_claims)?;
        verify_wit_pub(
            "pi_gqa_esm_caus",
            esm_ev,
            1,
            M1_E_SM_RAW,
            None,
            &eval_caus,
            zc4,
            &mut term_cur,
            &mut ein_cur,
            &mut online_claims,
        )?;

        let zc5 = z_tr.squeeze_ext10_vec(b"gqa_zc5", 14, true);
        verify_wit_pub(
            "pi_gqa_psm_caus",
            Ext10::ZERO,
            1,
            M1_P_SM,
            None,
            &eval_non_caus,
            zc5,
            &mut term_cur,
            &mut ein_cur,
            &mut online_claims,
        )?;

        let zc6 = z_tr.squeeze_ext10_vec(b"gqa_zc6", 14, true);
        let dpsm_ev = pull_init_eval(
            1,
            M1_DIFF_PSM,
            zc6.clone(),
            &mut init_cur,
            &mut online_claims,
        )?;
        let (ch6, wr6) = verify_wit_pub(
            "pi_gqa_dpsm_caus",
            dpsm_ev,
            1,
            999,
            None,
            &eval_caus,
            zc6,
            &mut term_cur,
            &mut ein_cur,
            &mut online_claims,
        )?;
        online_claims[1].push(JointLinearClaimExt10 {
            terms: vec![
                LinearTermExt10::PointEval {
                    subtable: M1_Z_SM,
                    point: ch6[4..].to_vec(),
                    weight: Ext10::ONE,
                },
                LinearTermExt10::PointEval {
                    subtable: M1_REM_PSM,
                    point: ch6,
                    weight: Ext10::ONE.neg(),
                },
            ],
            rhs: wr6.add(Ext10::ONE),
        });
    }

    for (g_idx, cfg) in RMS_CFGS.iter().enumerate() {
        let spec = ["pi_rms0_dnorm", "pi_rms1_dnorm", "pi_rms2_dnorm"][g_idx];
        let b = cfg.grp * RGRP_STRIDE;
        let zr = z_tr.squeeze_ext10_vec(b"rmsdn_zr", cfg.m_row, true);
        let dn_ev = pull_init_eval(
            3,
            b + RGRP_DIFF_NORM,
            zr.clone(),
            &mut init_cur,
            &mut online_claims,
        )?;
        let eval_act = |ch: &[Ext10]| -> Ext10 { eval_rms_group_act_mle(g_idx, ch) };
        let (chr, wr) = verify_wit_pub(
            spec,
            dn_ev,
            3,
            999,
            None,
            &eval_act,
            zr,
            &mut term_cur,
            &mut ein_cur,
            &mut online_claims,
        )?;
        online_claims[3].push(JointLinearClaimExt10 {
            terms: vec![
                LinearTermExt10::PointEval {
                    subtable: b + RGRP_POW4,
                    point: chr.clone(),
                    weight: Ext10::ONE,
                },
                LinearTermExt10::PointEval {
                    subtable: b + RGRP_RNORM,
                    point: chr,
                    weight: Ext10::ONE.neg(),
                },
            ],
            rhs: wr.add(Ext10::ONE),
        });
    }

    // Step E: Verify all `29` `sec_sec_proofs`:
    let mut ss_idx = 0usize;
    {
        let sp = &receipt.sec_sec_proofs[ss_idx];
        ss_idx += 1;
        let z17 = z_tr.squeeze_ext10_vec(b"gmrec_z", 17, true);
        let gm_ev = pull_init_eval(0, M0_GAMMA, z17.clone(), &mut init_cur, &mut online_claims)?;
        let rgm_ev = pull_init_eval(
            0,
            M0_REM_GAMMA,
            z17.clone(),
            &mut init_cur,
            &mut online_claims,
        )?;
        let g_act = eval_lt_const_mle(&z17[12..17], NUM_GDN_LAYERS);
        let i_diag = g_act.mul(eq_mle_ext10(&z17[4..8], &z17[8..12]));
        let i_gt = g_act.mul(eval_cmp_ij_mle(&z17[4..8], &z17[8..12], true));
        let claim = gm_ev
            .sub(i_diag.scale_bb(512))
            .scale_bb(4096)
            .add(rgm_ev)
            .sub(i_gt.scale_bb(2048));
        let (rho, ch, term) = check_ein(claim, 17, 0, &z17, &sp.prf, &mut ein_cur)?;
        let eq_i = build_eq_table_lsb_ext10(&ch[4..8]);
        let eq_j = build_eq_table_lsb_ext10(&ch[8..12]);
        let mut terms_gp = Vec::with_capacity(120);
        for (j, &eq_j_val) in eq_j.iter().enumerate() {
            for ip in j..15 {
                terms_gp.push(LinearTermExt10::PointEval {
                    subtable: M0_GAMMA,
                    point: concat_pts(&[
                        &ch[..4],
                        &bits_to_ext10(ip, 4),
                        &bits_to_ext10(j, 4),
                        &ch[12..17],
                    ]),
                    weight: eq_i[ip + 1].mul(eq_j_val),
                });
            }
        }
        online_claims[0].push(JointLinearClaimExt10 {
            terms: terms_gp,
            rhs: sp.left_at_r,
        });
        let al_ev = pull_term_eval(
            0,
            M0_ALPHA_Q12,
            concat_pts(&[&ch[..8], &ch[12..17]]),
            &mut term_cur,
            &mut online_claims,
        )?;
        let (w_sum, w_at) = GMaskExt10::build_spec_weights(&gm_specs, "ss_gdn_gamma_rec", &ch);
        online_claims[2].push(JointLinearClaimExt10::gmask_sum_claim(
            gm_limb_ids,
            &w_sum,
            sp.prf.gmask_sum,
        ));
        online_claims[2].push(JointLinearClaimExt10::hvzk_terminal_weld(
            Vec::new(),
            gm_limb_ids,
            &w_at,
            rho,
            term.sub(eq_mle_ext10(&z17, &ch).mul(sp.left_at_r).mul(al_ev)),
        ));
    }

    {
        let sp = &receipt.sec_sec_proofs[ss_idx];
        ss_idx += 1;
        let z_h = z_tr.squeeze_ext10_vec(b"dkk_zh", 4, true);
        let z_i = z_tr.squeeze_ext10_vec(b"dkk_zi", 4, true);
        let z_j = z_tr.squeeze_ext10_vec(b"dkk_zj", 4, true);
        let z_g = z_tr.squeeze_ext10_vec(b"dkk_zg", 5, true);
        let pt17 = concat_pts(&[&z_h, &z_i, &z_j, &z_g]);
        let dkk_ev = pull_init_eval(0, M0_DKK, pt17.clone(), &mut init_cur, &mut online_claims)?;
        let rdkk_ev = pull_init_eval(0, M0_REM_DKK, pt17, &mut init_cur, &mut online_claims)?;
        let claim = dkk_ev
            .scale_bb(512)
            .add(rdkk_ev)
            .sub(eval_lt_const_mle(&z_g, NUM_GDN_LAYERS).scale_bb(256));
        let z_hg = concat_pts(&[&z_h, &z_g]);
        let (rho, ch, term) = check_ein(claim, 9, 7, &z_hg, &sp.prf, &mut ein_cur)?;
        let r_val = next_term_raw(&mut term_cur)?;
        let (r_h, r_g, r_d) = (&ch[..4], &ch[4..9], &ch[9..16]);
        let eq_rg = build_eq_table_lsb_ext10(r_g);
        let b1 = RGRP_STRIDE;
        let mut t_i = Vec::with_capacity(18);
        let mut t_j = Vec::with_capacity(18);
        for (g, &eq_rg_g) in eq_rg[..NUM_GDN_LAYERS].iter().enumerate() {
            let gkb = bits_to_ext10(3 * g + 1, 6);
            t_i.push(LinearTermExt10::PointEval {
                subtable: b1 + RGRP_YOUT,
                point: concat_pts(&[r_d, r_h, &z_i, &gkb]),
                weight: eq_rg_g,
            });
            t_j.push(LinearTermExt10::PointEval {
                subtable: b1 + RGRP_YOUT,
                point: concat_pts(&[r_d, r_h, &z_j, &gkb]),
                weight: eq_rg_g,
            });
        }
        online_claims[3].push(JointLinearClaimExt10 {
            terms: t_i,
            rhs: sp.left_at_r,
        });
        online_claims[3].push(JointLinearClaimExt10 {
            terms: t_j,
            rhs: r_val,
        });
        let (w_sum, w_at) = GMaskExt10::build_spec_weights(&gm_specs, "ss_gdn_dkk", &ch);
        online_claims[2].push(JointLinearClaimExt10::gmask_sum_claim(
            gm_limb_ids,
            &w_sum,
            sp.prf.gmask_sum,
        ));
        online_claims[2].push(JointLinearClaimExt10::hvzk_terminal_weld(
            Vec::new(),
            gm_limb_ids,
            &w_at,
            rho,
            term.sub(eq_mle_ext10(&z_hg, &ch[..9]).mul(sp.left_at_r).mul(r_val)),
        ));
    }

    {
        let sp = &receipt.sec_sec_proofs[ss_idx];
        ss_idx += 1;
        let z17 = z_tr.squeeze_ext10_vec(b"bg_z", 17, true);
        let bg_ev = pull_init_eval(0, M0_BG, z17.clone(), &mut init_cur, &mut online_claims)?;
        let rbg_ev = pull_init_eval(0, M0_REM_BG, z17.clone(), &mut init_cur, &mut online_claims)?;
        let claim = bg_ev
            .scale_bb(1024)
            .add(rbg_ev)
            .sub(eval_lt_const_mle(&z17[12..17], NUM_GDN_LAYERS).scale_bb(512));
        let (rho, ch, term) = check_ein(claim, 17, 0, &z17, &sp.prf, &mut ein_cur)?;
        let b_ev = pull_term_eval(
            0,
            M0_BETA_Q10,
            concat_pts(&[&ch[..8], &ch[12..17]]),
            &mut term_cur,
            &mut online_claims,
        )?;
        if sp.left_at_r != b_ev {
            return Err("ss_gdn_bg left_at_r mismatch".into());
        }
        let gm_ev = pull_term_eval(0, M0_GAMMA, ch.clone(), &mut term_cur, &mut online_claims)?;
        let (w_sum, w_at) = GMaskExt10::build_spec_weights(&gm_specs, "ss_gdn_bg", &ch);
        online_claims[2].push(JointLinearClaimExt10::gmask_sum_claim(
            gm_limb_ids,
            &w_sum,
            sp.prf.gmask_sum,
        ));
        online_claims[2].push(JointLinearClaimExt10::hvzk_terminal_weld(
            Vec::new(),
            gm_limb_ids,
            &w_at,
            rho,
            term.sub(eq_mle_ext10(&z17, &ch).mul(sp.left_at_r).mul(gm_ev)),
        ));
    }

    {
        let sp = &receipt.sec_sec_proofs[ss_idx];
        ss_idx += 1;
        let z17 = z_tr.squeeze_ext10_vec(b"lwy_z", 17, true);
        let lwy_ev = pull_init_eval(0, M0_L_WY, z17.clone(), &mut init_cur, &mut online_claims)?;
        let rlwy_ev = pull_init_eval(
            0,
            M0_REM_LWY,
            z17.clone(),
            &mut init_cur,
            &mut online_claims,
        )?;
        let i_gt = eval_lt_const_mle(&z17[12..17], NUM_GDN_LAYERS).mul(eval_cmp_ij_mle(
            &z17[4..8],
            &z17[8..12],
            true,
        ));
        let claim = lwy_ev.scale_bb(512).add(rlwy_ev).sub(i_gt.scale_bb(256));
        let (rho, ch, term) = check_ein(claim, 17, 0, &z17, &sp.prf, &mut ein_cur)?;
        let eq_i = build_eq_table_lsb_ext10(&ch[4..8]);
        let eq_j = build_eq_table_lsb_ext10(&ch[8..12]);
        let mut dkk_terms = Vec::with_capacity(120);
        for (j, &eq_j_val) in eq_j.iter().enumerate() {
            for (i, &eq_i_val) in eq_i.iter().enumerate().skip(j + 1) {
                dkk_terms.push(LinearTermExt10::PointEval {
                    subtable: M0_DKK,
                    point: concat_pts(&[
                        &ch[..4],
                        &bits_to_ext10(i, 4),
                        &bits_to_ext10(j, 4),
                        &ch[12..17],
                    ]),
                    weight: eq_i_val.mul(eq_j_val),
                });
            }
        }
        online_claims[0].push(JointLinearClaimExt10 {
            terms: dkk_terms,
            rhs: sp.left_at_r,
        });
        let bg_ev = pull_term_eval(0, M0_BG, ch.clone(), &mut term_cur, &mut online_claims)?;
        let (w_sum, w_at) = GMaskExt10::build_spec_weights(&gm_specs, "ss_gdn_lwy", &ch);
        online_claims[2].push(JointLinearClaimExt10::gmask_sum_claim(
            gm_limb_ids,
            &w_sum,
            sp.prf.gmask_sum,
        ));
        online_claims[2].push(JointLinearClaimExt10::hvzk_terminal_weld(
            Vec::new(),
            gm_limb_ids,
            &w_at,
            rho,
            term.sub(eq_mle_ext10(&z17, &ch).mul(sp.left_at_r).mul(bg_ev)),
        ));
    }

    {
        let sp = &receipt.sec_sec_proofs[ss_idx];
        ss_idx += 1;
        let z_h = z_tr.squeeze_ext10_vec(b"dqk_zh", 4, true);
        let z_i = z_tr.squeeze_ext10_vec(b"dqk_zi", 4, true);
        let z_j = z_tr.squeeze_ext10_vec(b"dqk_zj", 4, true);
        let z_g = z_tr.squeeze_ext10_vec(b"dqk_zg", 5, true);
        let pt17 = concat_pts(&[&z_h, &z_i, &z_j, &z_g]);
        let dqk_ev = pull_init_eval(0, M0_DQK, pt17.clone(), &mut init_cur, &mut online_claims)?;
        let rdqk_ev = pull_init_eval(0, M0_REM_DQK, pt17, &mut init_cur, &mut online_claims)?;
        let claim = dqk_ev
            .scale_bb(724)
            .add(rdqk_ev)
            .sub(eval_lt_const_mle(&z_g, NUM_GDN_LAYERS).scale_bb(362));
        let z_hg = concat_pts(&[&z_h, &z_g]);
        let (rho, ch, term) = check_ein(claim, 9, 7, &z_hg, &sp.prf, &mut ein_cur)?;
        let r_val = next_term_raw(&mut term_cur)?;
        let (r_h, r_g, r_d) = (&ch[..4], &ch[4..9], &ch[9..16]);
        let eq_rg = build_eq_table_lsb_ext10(r_g);
        let b1 = RGRP_STRIDE;
        let mut t_i = Vec::with_capacity(18);
        let mut t_j = Vec::with_capacity(18);
        for (g, &eq_rg_g) in eq_rg[..NUM_GDN_LAYERS].iter().enumerate() {
            t_i.push(LinearTermExt10::PointEval {
                subtable: b1 + RGRP_YOUT,
                point: concat_pts(&[r_d, r_h, &z_i, &bits_to_ext10(3 * g, 6)]),
                weight: eq_rg_g,
            });
            t_j.push(LinearTermExt10::PointEval {
                subtable: b1 + RGRP_YOUT,
                point: concat_pts(&[r_d, r_h, &z_j, &bits_to_ext10(3 * g + 1, 6)]),
                weight: eq_rg_g,
            });
        }
        online_claims[3].push(JointLinearClaimExt10 {
            terms: t_i,
            rhs: sp.left_at_r,
        });
        online_claims[3].push(JointLinearClaimExt10 {
            terms: t_j,
            rhs: r_val,
        });
        let (w_sum, w_at) = GMaskExt10::build_spec_weights(&gm_specs, "ss_gdn_dqk", &ch);
        online_claims[2].push(JointLinearClaimExt10::gmask_sum_claim(
            gm_limb_ids,
            &w_sum,
            sp.prf.gmask_sum,
        ));
        online_claims[2].push(JointLinearClaimExt10::hvzk_terminal_weld(
            Vec::new(),
            gm_limb_ids,
            &w_at,
            rho,
            term.sub(eq_mle_ext10(&z_hg, &ch[..9]).mul(sp.left_at_r).mul(r_val)),
        ));
    }

    {
        let sp = &receipt.sec_sec_proofs[ss_idx];
        ss_idx += 1;
        let z17 = z_tr.squeeze_ext10_vec(b"awy_z", 17, true);
        let awy_ev = pull_init_eval(0, M0_A_WY, z17.clone(), &mut init_cur, &mut online_claims)?;
        let rawy_ev = pull_init_eval(
            0,
            M0_REM_AWY,
            z17.clone(),
            &mut init_cur,
            &mut online_claims,
        )?;
        let i_ge = eval_lt_const_mle(&z17[12..17], NUM_GDN_LAYERS).mul(eval_cmp_ij_mle(
            &z17[4..8],
            &z17[8..12],
            false,
        ));
        let claim = awy_ev.scale_bb(512).add(rawy_ev).sub(i_ge.scale_bb(256));
        let (rho, ch, term) = check_ein(claim, 17, 0, &z17, &sp.prf, &mut ein_cur)?;
        let dqk_ev = pull_term_eval(0, M0_DQK, ch.clone(), &mut term_cur, &mut online_claims)?;
        if sp.left_at_r != dqk_ev {
            return Err("ss_gdn_awy left_at_r mismatch".into());
        }
        let gm_ev = pull_term_eval(0, M0_GAMMA, ch.clone(), &mut term_cur, &mut online_claims)?;
        let (w_sum, w_at) = GMaskExt10::build_spec_weights(&gm_specs, "ss_gdn_awy", &ch);
        online_claims[2].push(JointLinearClaimExt10::gmask_sum_claim(
            gm_limb_ids,
            &w_sum,
            sp.prf.gmask_sum,
        ));
        online_claims[2].push(JointLinearClaimExt10::hvzk_terminal_weld(
            Vec::new(),
            gm_limb_ids,
            &w_at,
            rho,
            term.sub(eq_mle_ext10(&z17, &ch).mul(sp.left_at_r).mul(gm_ev)),
        ));
    }

    {
        let sp = &receipt.sec_sec_proofs[ss_idx];
        ss_idx += 1;
        let z20 = z_tr.squeeze_ext10_vec(b"vb_z", 20, true);
        let vb_ev = pull_init_eval(0, M0_V_BETA, z20.clone(), &mut init_cur, &mut online_claims)?;
        let rvb_ev = pull_init_eval(
            0,
            M0_REM_VBETA,
            z20.clone(),
            &mut init_cur,
            &mut online_claims,
        )?;
        let claim = vb_ev
            .scale_bb(256)
            .add(rvb_ev)
            .sub(eval_lt_const_mle(&z20[15..20], NUM_GDN_LAYERS).scale_bb(128));
        let (rho, ch, term) = check_ein(claim, 20, 0, &z20, &sp.prf, &mut ein_cur)?;
        let eq_rg = build_eq_table_lsb_ext10(&ch[15..20]);
        let b_terms: Vec<LinearTermExt10> = (0..NUM_GDN_LAYERS)
            .map(|g| LinearTermExt10::PointEval {
                subtable: M0_BETA_Q10,
                point: concat_pts(&[&ch[7..15], &bits_to_ext10(g, 5)]),
                weight: eq_rg[g],
            })
            .collect();
        online_claims[0].push(JointLinearClaimExt10 {
            terms: b_terms,
            rhs: sp.left_at_r,
        });
        let vr_pt = concat_pts(&[&ch[..11], &[Ext10::ZERO, Ext10::ONE], &ch[11..20]]);
        let vr_ev = pull_term_eval(0, M0_CONV_SILU, vr_pt, &mut term_cur, &mut online_claims)?;
        let (w_sum, w_at) = GMaskExt10::build_spec_weights(&gm_specs, "ss_gdn_vbeta", &ch);
        online_claims[2].push(JointLinearClaimExt10::gmask_sum_claim(
            gm_limb_ids,
            &w_sum,
            sp.prf.gmask_sum,
        ));
        online_claims[2].push(JointLinearClaimExt10::hvzk_terminal_weld(
            Vec::new(),
            gm_limb_ids,
            &w_at,
            rho,
            term.sub(eq_mle_ext10(&z20, &ch).mul(sp.left_at_r).mul(vr_ev)),
        ));
    }

    for (spec, mat_st, out_st, rem_st, is_solve) in [
        ("ss_gdn_uwy_solve", M0_L_WY, M0_U_WY, M0_REM_UWY, true),
        ("ss_gdn_ywy_read", M0_A_WY, M0_Y_WY, M0_REM_YWY, false),
    ] {
        let sp = &receipt.sec_sec_proofs[ss_idx];
        ss_idx += 1;
        let z_d = z_tr.squeeze_ext10_vec(b"wy_zd", 7, true);
        let z_h = z_tr.squeeze_ext10_vec(b"wy_zh", 4, true);
        let z_i = z_tr.squeeze_ext10_vec(b"wy_zi", 4, true);
        let z_g = z_tr.squeeze_ext10_vec(b"wy_zg", 5, true);
        let pt20 = concat_pts(&[&z_d, &z_h, &z_i, &z_g]);
        let g_act = eval_lt_const_mle(&z_g, NUM_GDN_LAYERS);
        let claim = if is_solve {
            let vb_ev = pull_init_eval(
                0,
                M0_V_BETA,
                pt20.clone(),
                &mut init_cur,
                &mut online_claims,
            )?;
            let uw_ev = pull_init_eval(0, out_st, pt20.clone(), &mut init_cur, &mut online_claims)?;
            let rw_ev = pull_init_eval(0, rem_st, pt20, &mut init_cur, &mut online_claims)?;
            vb_ev
                .sub(uw_ev)
                .scale_bb(512)
                .add(g_act.scale_bb(256))
                .sub(rw_ev)
        } else {
            let yw_ev = pull_init_eval(0, out_st, pt20.clone(), &mut init_cur, &mut online_claims)?;
            let ry_ev = pull_init_eval(0, rem_st, pt20, &mut init_cur, &mut online_claims)?;
            yw_ev.scale_bb(1024).add(ry_ev).sub(g_act.scale_bb(512))
        };
        let z_hg = concat_pts(&[&z_h, &z_g]);
        let (rho, ch, term) = check_ein(claim, 9, 4, &z_hg, &sp.prf, &mut ein_cur)?;
        let (r_h, r_g, r_j) = (&ch[..4], &ch[4..9], &ch[9..13]);
        online_claims[0].push(JointLinearClaimExt10::point_eval(
            mat_st,
            concat_pts(&[r_h, &z_i, r_j, r_g]),
            sp.left_at_r,
        ));
        let u_ev = pull_term_eval(
            0,
            M0_U_WY,
            concat_pts(&[&z_d, r_h, r_j, r_g]),
            &mut term_cur,
            &mut online_claims,
        )?;
        let (w_sum, w_at) = GMaskExt10::build_spec_weights(&gm_specs, spec, &ch);
        online_claims[2].push(JointLinearClaimExt10::gmask_sum_claim(
            gm_limb_ids,
            &w_sum,
            sp.prf.gmask_sum,
        ));
        online_claims[2].push(JointLinearClaimExt10::hvzk_terminal_weld(
            Vec::new(),
            gm_limb_ids,
            &w_at,
            rho,
            term.sub(eq_mle_ext10(&z_hg, &ch[..9]).mul(sp.left_at_r).mul(u_ev)),
        ));
    }

    {
        let sp = &receipt.sec_sec_proofs[ss_idx];
        ss_idx += 1;
        let z20 = z_tr.squeeze_ext10_vec(b"gg_z", 20, true);
        let gt_ev = pull_init_eval(0, M0_GATED, z20.clone(), &mut init_cur, &mut online_claims)?;
        let rgt_ev = pull_init_eval(
            0,
            M0_REM_GATED,
            z20.clone(),
            &mut init_cur,
            &mut online_claims,
        )?;
        let claim = gt_ev
            .scale_bb(256)
            .add(rgt_ev)
            .sub(eval_lt_const_mle(&z20[15..20], NUM_GDN_LAYERS).scale_bb(128));
        let (rho, ch, term) = check_ein(claim, 20, 0, &z20, &sp.prf, &mut ein_cur)?;
        let eq_rg = build_eq_table_lsb_ext10(&ch[15..20]);
        let b1 = RGRP_STRIDE;
        let mut yn_terms = Vec::with_capacity(18);
        for (g, &eq_rg_g) in eq_rg[..NUM_GDN_LAYERS].iter().enumerate() {
            yn_terms.push(LinearTermExt10::PointEval {
                subtable: b1 + RGRP_YOUT,
                point: concat_pts(&[&ch[..15], &bits_to_ext10(3 * g + 2, 6)]),
                weight: eq_rg_g,
            });
        }
        online_claims[3].push(JointLinearClaimExt10 {
            terms: yn_terms,
            rhs: sp.left_at_r,
        });
        let zs_ev = pull_term_eval(0, M0_Z_SILU, ch.clone(), &mut term_cur, &mut online_claims)?;
        let (w_sum, w_at) = GMaskExt10::build_spec_weights(&gm_specs, "ss_gdn_gated", &ch);
        online_claims[2].push(JointLinearClaimExt10::gmask_sum_claim(
            gm_limb_ids,
            &w_sum,
            sp.prf.gmask_sum,
        ));
        online_claims[2].push(JointLinearClaimExt10::hvzk_terminal_weld(
            Vec::new(),
            gm_limb_ids,
            &w_at,
            rho,
            term.sub(eq_mle_ext10(&z20, &ch).mul(sp.left_at_r).mul(zs_ev)),
        ));
    }

    {
        let sp = &receipt.sec_sec_proofs[ss_idx];
        ss_idx += 1;
        let z_tj = z_tr.squeeze_ext10_vec(b"qk_ztj", 4, true);
        let z_ti = z_tr.squeeze_ext10_vec(b"qk_zti", 4, true);
        let z_hq = z_tr.squeeze_ext10_vec(b"qk_zhq", 3, true);
        let z_q = z_tr.squeeze_ext10_vec(b"qk_zq", 3, true);
        let pt14 = concat_pts(&[&z_tj, &z_ti, &z_hq, &z_q]);
        let sc_ev = pull_init_eval(1, M1_SC_Q8, pt14.clone(), &mut init_cur, &mut online_claims)?;
        let rsc_ev = pull_init_eval(1, M1_REM_SC, pt14, &mut init_cur, &mut online_claims)?;
        let i_caus =
            eval_lt_const_mle(&z_q, NUM_GQA_LAYERS).mul(eval_cmp_ij_mle(&z_ti, &z_tj, false));
        let claim = sc_ev.scale_bb(64).add(rsc_ev).sub(i_caus.scale_bb(32));
        let z10 = concat_pts(&[&z_ti, &z_hq, &z_q]);
        let (rho, ch, term) = check_ein(claim, 10, 8, &z10, &sp.prf, &mut ein_cur)?;
        let (r_ti, r_hq, r_q, r_dh) = (&ch[..4], &ch[4..7], &ch[7..10], &ch[10..18]);
        let eq_tj = build_eq_table_lsb_ext10(&z_tj);
        let eq_rti = build_eq_table_lsb_ext10(r_ti);
        let eq_rq = build_eq_table_lsb_ext10(r_q);
        let mut k_terms = Vec::with_capacity(96);
        for (q, &eq_rq_q) in eq_rq[..NUM_GQA_LAYERS].iter().enumerate() {
            let q_bits = bits_to_ext10(q, 3);
            for tj in 0..16 {
                let mut sum_ti = Ext10::ZERO;
                for &eti in &eq_rti[tj..16] {
                    sum_ti = sum_ti.add(eti);
                }
                k_terms.push(LinearTermExt10::PointEval {
                    subtable: M1_KH_R,
                    point: concat_pts(&[r_dh, &[r_hq[2]], &bits_to_ext10(tj, 4), &q_bits]),
                    weight: eq_rq_q.mul(eq_tj[tj]).mul(sum_ti),
                });
            }
        }
        online_claims[1].push(JointLinearClaimExt10 {
            terms: k_terms,
            rhs: sp.left_at_r,
        });
        let q_ev = pull_term_eval(
            1,
            M1_QH_R,
            concat_pts(&[r_dh, r_hq, r_ti, r_q]),
            &mut term_cur,
            &mut online_claims,
        )?;
        let (w_sum, w_at) = GMaskExt10::build_spec_weights(&gm_specs, "ss_gqa_qk", &ch);
        online_claims[2].push(JointLinearClaimExt10::gmask_sum_claim(
            gm_limb_ids,
            &w_sum,
            sp.prf.gmask_sum,
        ));
        online_claims[2].push(JointLinearClaimExt10::hvzk_terminal_weld(
            Vec::new(),
            gm_limb_ids,
            &w_at,
            rho,
            term.sub(eq_mle_ext10(&z10, &ch[..10]).mul(sp.left_at_r).mul(q_ev)),
        ));
    }

    {
        let sp = &receipt.sec_sec_proofs[ss_idx];
        ss_idx += 1;
        let z14 = z_tr.squeeze_ext10_vec(b"selb_z", 14, true);
        let (rho, ch, term) = check_ein(Ext10::ZERO, 14, 0, &z14, &sp.prf, &mut ein_cur)?;
        online_claims[1].push(JointLinearClaimExt10::point_eval(
            M1_SEL_MAX,
            ch.clone(),
            sp.left_at_r,
        ));
        let (w_sum, w_at) = GMaskExt10::build_spec_weights(&gm_specs, "ss_gqa_sel_bool", &ch);
        online_claims[2].push(JointLinearClaimExt10::gmask_sum_claim(
            gm_limb_ids,
            &w_sum,
            sp.prf.gmask_sum,
        ));
        online_claims[2].push(JointLinearClaimExt10::hvzk_terminal_weld(
            Vec::new(),
            gm_limb_ids,
            &w_at,
            rho,
            term.sub(
                eq_mle_ext10(&z14, &ch)
                    .mul(sp.left_at_r)
                    .mul(Ext10::ONE.sub(sp.left_at_r)),
            ),
        ));
    }

    {
        let sp = &receipt.sec_sec_proofs[ss_idx];
        ss_idx += 1;
        let z14 = z_tr.squeeze_ext10_vec(b"selm_z", 14, true);
        let (rho, ch, term) = check_ein(Ext10::ZERO, 14, 0, &z14, &sp.prf, &mut ein_cur)?;
        online_claims[1].push(JointLinearClaimExt10::point_eval(
            M1_SEL_MAX,
            ch.clone(),
            sp.left_at_r,
        ));
        let m_ev = pull_term_eval(
            1,
            M1_M_MAX,
            ch[4..].to_vec(),
            &mut term_cur,
            &mut online_claims,
        )?;
        let sc_ev = pull_term_eval(1, M1_SC_Q8, ch.clone(), &mut term_cur, &mut online_claims)?;
        let (w_sum, w_at) = GMaskExt10::build_spec_weights(&gm_specs, "ss_gqa_sel_max", &ch);
        online_claims[2].push(JointLinearClaimExt10::gmask_sum_claim(
            gm_limb_ids,
            &w_sum,
            sp.prf.gmask_sum,
        ));
        online_claims[2].push(JointLinearClaimExt10::hvzk_terminal_weld(
            Vec::new(),
            gm_limb_ids,
            &w_at,
            rho,
            term.sub(
                eq_mle_ext10(&z14, &ch)
                    .mul(sp.left_at_r)
                    .mul(m_ev.sub(sc_ev)),
            ),
        ));
    }

    {
        let sp = &receipt.sec_sec_proofs[ss_idx];
        ss_idx += 1;
        let z14 = z_tr.squeeze_ext10_vec(b"psmd_z", 14, true);
        let esm_ev = pull_init_eval(1, M1_E_SM, z14.clone(), &mut init_cur, &mut online_claims)?;
        let rpsm_ev = pull_init_eval(
            1,
            M1_REM_PSM,
            z14.clone(),
            &mut init_cur,
            &mut online_claims,
        )?;
        let claim = esm_ev.scale_bb(2048).sub(rpsm_ev);
        let (rho, ch, term) = check_ein(claim, 14, 0, &z14, &sp.prf, &mut ein_cur)?;
        online_claims[1].push(JointLinearClaimExt10::point_eval(
            M1_Z_SM,
            ch[4..].to_vec(),
            sp.left_at_r,
        ));
        let p_ev = pull_term_eval(1, M1_P_SM, ch.clone(), &mut term_cur, &mut online_claims)?;
        let (w_sum, w_at) = GMaskExt10::build_spec_weights(&gm_specs, "ss_gqa_psm_div", &ch);
        online_claims[2].push(JointLinearClaimExt10::gmask_sum_claim(
            gm_limb_ids,
            &w_sum,
            sp.prf.gmask_sum,
        ));
        online_claims[2].push(JointLinearClaimExt10::hvzk_terminal_weld(
            Vec::new(),
            gm_limb_ids,
            &w_at,
            rho,
            term.sub(eq_mle_ext10(&z14, &ch).mul(sp.left_at_r).mul(p_ev)),
        ));
    }

    {
        let sp = &receipt.sec_sec_proofs[ss_idx];
        ss_idx += 1;
        let z_dh = z_tr.squeeze_ext10_vec(b"pv_zdh", 8, true);
        let z_hq = z_tr.squeeze_ext10_vec(b"pv_zhq", 3, true);
        let z_ti = z_tr.squeeze_ext10_vec(b"pv_zti", 4, true);
        let z_q = z_tr.squeeze_ext10_vec(b"pv_zq", 3, true);
        let pt18 = concat_pts(&[&z_dh, &z_hq, &z_ti, &z_q]);
        let aoh_ev = pull_init_eval(1, M1_AO_H, pt18.clone(), &mut init_cur, &mut online_claims)?;
        let raoh_ev = pull_init_eval(1, M1_REM_AOH, pt18, &mut init_cur, &mut online_claims)?;
        let claim = aoh_ev
            .scale_bb(2048)
            .add(raoh_ev)
            .sub(eval_lt_const_mle(&z_q, NUM_GQA_LAYERS).scale_bb(1024));
        let z6 = concat_pts(&[&z_hq, &z_q]);
        let (rho, ch, term) = check_ein(claim, 6, 4, &z6, &sp.prf, &mut ein_cur)?;
        let (r_hq, r_q, r_tj) = (&ch[..3], &ch[3..6], &ch[6..10]);
        online_claims[1].push(JointLinearClaimExt10::point_eval(
            M1_P_SM,
            concat_pts(&[r_tj, &z_ti, r_hq, r_q]),
            sp.left_at_r,
        ));
        let v_ev = pull_term_eval(
            1,
            M1_V_PROJ,
            concat_pts(&[&z_dh, &[r_hq[2]], r_tj, r_q]),
            &mut term_cur,
            &mut online_claims,
        )?;
        let (w_sum, w_at) = GMaskExt10::build_spec_weights(&gm_specs, "ss_gqa_pv", &ch);
        online_claims[2].push(JointLinearClaimExt10::gmask_sum_claim(
            gm_limb_ids,
            &w_sum,
            sp.prf.gmask_sum,
        ));
        online_claims[2].push(JointLinearClaimExt10::hvzk_terminal_weld(
            Vec::new(),
            gm_limb_ids,
            &w_at,
            rho,
            term.sub(eq_mle_ext10(&z6, &ch[..6]).mul(sp.left_at_r).mul(v_ev)),
        ));
    }

    {
        let sp = &receipt.sec_sec_proofs[ss_idx];
        ss_idx += 1;
        let z18 = z_tr.squeeze_ext10_vec(b"aog_z", 18, true);
        let aog_ev = pull_init_eval(1, M1_AO_G, z18.clone(), &mut init_cur, &mut online_claims)?;
        let raog_ev = pull_init_eval(
            1,
            M1_REM_AOG,
            z18.clone(),
            &mut init_cur,
            &mut online_claims,
        )?;
        let claim = aog_ev
            .scale_bb(1024)
            .add(raog_ev)
            .sub(eval_lt_const_mle(&z18[15..18], NUM_GQA_LAYERS).scale_bb(512));
        let (rho, ch, term) = check_ein(claim, 18, 0, &z18, &sp.prf, &mut ein_cur)?;
        online_claims[1].push(JointLinearClaimExt10::point_eval(
            M1_AO_H,
            ch.clone(),
            sp.left_at_r,
        ));
        let sg_ev = pull_term_eval(
            1,
            M1_SIG_GATE,
            ch.clone(),
            &mut term_cur,
            &mut online_claims,
        )?;
        let (w_sum, w_at) = GMaskExt10::build_spec_weights(&gm_specs, "ss_gqa_aog", &ch);
        online_claims[2].push(JointLinearClaimExt10::gmask_sum_claim(
            gm_limb_ids,
            &w_sum,
            sp.prf.gmask_sum,
        ));
        online_claims[2].push(JointLinearClaimExt10::hvzk_terminal_weld(
            Vec::new(),
            gm_limb_ids,
            &w_at,
            rho,
            term.sub(eq_mle_ext10(&z18, &ch).mul(sp.left_at_r).mul(sg_ev)),
        ));
    }

    {
        let sp = &receipt.sec_sec_proofs[ss_idx];
        ss_idx += 1;
        let z21 = z_tr.squeeze_ext10_vec(b"swg_z", 21, true);
        let sw_ev = pull_init_eval(2, M2_SWIGLU, z21.clone(), &mut init_cur, &mut online_claims)?;
        let rsw_ev = pull_init_eval(
            2,
            M2_REM_SWIGLU,
            z21.clone(),
            &mut init_cur,
            &mut online_claims,
        )?;
        let act_mlp =
            eval_lt_const_mle(&z21[..12], D_FF).mul(eval_lt_const_mle(&z21[16..21], NUM_LAYERS));
        let claim = sw_ev.scale_bb(512).add(rsw_ev).sub(act_mlp.scale_bb(256));
        let (rho, ch, term) = check_ein(claim, 21, 0, &z21, &sp.prf, &mut ein_cur)?;
        online_claims[2].push(JointLinearClaimExt10::point_eval(
            M2_GATE_SILU,
            ch.clone(),
            sp.left_at_r,
        ));
        let (w_sum, w_at) = GMaskExt10::build_spec_weights(&gm_specs, "ss_mlp_swiglu", &ch);
        online_claims[2].push(JointLinearClaimExt10::gmask_sum_claim(
            gm_limb_ids,
            &w_sum,
            sp.prf.gmask_sum,
        ));
        online_claims[2].push(JointLinearClaimExt10::hvzk_terminal_weld(
            vec![LinearTermExt10::PointEval {
                subtable: M2_MLP_UP,
                point: ch.clone(),
                weight: eq_mle_ext10(&z21, &ch).mul(sp.left_at_r),
            }],
            gm_limb_ids,
            &w_at,
            rho,
            term,
        ));
    }

    let discharge_rms_xin_ver =
        |g_idx: usize,
         pt: &[Ext10],
         expected_val: Ext10,
         onl_cl: &mut [Vec<JointLinearClaimExt10>; 4]| {
            match g_idx {
                0 => {
                    let s5 = pt[19];
                    let pt19 = pt[..19].to_vec();
                    onl_cl[2].push(JointLinearClaimExt10 {
                        terms: vec![
                            LinearTermExt10::PointEval {
                                subtable: M2_H_IN,
                                point: pt19.clone(),
                                weight: Ext10::ONE.sub(s5),
                            },
                            LinearTermExt10::PointEval {
                                subtable: M2_H_MID,
                                point: pt19,
                                weight: s5,
                            },
                        ],
                        rhs: expected_val,
                    });
                }
                1 => {
                    let eq_gk = build_eq_table_lsb_ext10(&pt[15..21]);
                    let mut terms = Vec::with_capacity(54);
                    let two = Ext10::from_bb(2);
                    for g in 0..18 {
                        let g_bits = bits_to_ext10(g, 5);
                        terms.push(LinearTermExt10::PointEval {
                            subtable: M0_CONV_SILU,
                            point: concat_pts(&[
                                &pt[..11],
                                &[Ext10::ZERO, Ext10::ZERO],
                                &pt[11..15],
                                &g_bits,
                            ]),
                            weight: two.mul(eq_gk[3 * g]),
                        });
                        terms.push(LinearTermExt10::PointEval {
                            subtable: M0_CONV_SILU,
                            point: concat_pts(&[
                                &pt[..11],
                                &[Ext10::ONE, Ext10::ZERO],
                                &pt[11..15],
                                &g_bits,
                            ]),
                            weight: two.mul(eq_gk[3 * g + 1]),
                        });
                        terms.push(LinearTermExt10::PointEval {
                            subtable: M0_Y_WY,
                            point: concat_pts(&[&pt[..15], &g_bits]),
                            weight: eq_gk[3 * g + 2],
                        });
                    }
                    onl_cl[0].push(JointLinearClaimExt10 {
                        terms,
                        rhs: expected_val,
                    });
                }
                _ => {
                    let two = Ext10::from_bb(2);
                    let (h1, h2, h3) = (pt[9], pt[10], pt[11]);
                    onl_cl[1].push(JointLinearClaimExt10 {
                        terms: vec![
                            LinearTermExt10::PointEval {
                                subtable: M1_Q_RAW,
                                point: concat_pts(&[&pt[..11], &pt[12..19]]),
                                weight: two.mul(Ext10::ONE.sub(h3)),
                            },
                            LinearTermExt10::PointEval {
                                subtable: M1_K_RAW,
                                point: concat_pts(&[&pt[..9], &pt[12..19]]),
                                weight: two.mul(h3).mul(Ext10::ONE.sub(h2)).mul(Ext10::ONE.sub(h1)),
                            },
                        ],
                        rhs: expected_val,
                    });
                }
            }
        };

    for (g_idx, cfg) in RMS_CFGS.iter().enumerate() {
        let b = cfg.grp * RGRP_STRIDE;
        let mf = cfg.log_d + cfg.m_row;
        let mr = cfg.m_row;
        let specs = [
            ["ss_rms0_sq", "ss_rms0_p4u", "ss_rms0_p2r", "ss_rms0_xrho"],
            ["ss_rms1_sq", "ss_rms1_p4u", "ss_rms1_p2r", "ss_rms1_xrho"],
            ["ss_rms2_sq", "ss_rms2_p4u", "ss_rms2_p2r", "ss_rms2_xrho"],
        ][g_idx];

        {
            let sp = &receipt.sec_sec_proofs[ss_idx];
            ss_idx += 1;
            let z_sq = z_tr.squeeze_ext10_vec(b"rmssq_z", mf, true);
            let sqlo = pull_init_eval(
                3,
                b + RGRP_SQLO,
                z_sq.clone(),
                &mut init_cur,
                &mut online_claims,
            )?;
            let sqhi = pull_init_eval(
                3,
                b + RGRP_SQHI,
                z_sq.clone(),
                &mut init_cur,
                &mut online_claims,
            )?;
            let rsq = pull_init_eval(
                3,
                b + RGRP_RSQ,
                z_sq.clone(),
                &mut init_cur,
                &mut online_claims,
            )?;
            let claim = sqlo.add(sqhi.scale_bb(8192)).scale_bb(16).add(rsq);
            let (rho, ch, term) = check_ein(claim, mf, 0, &z_sq, &sp.prf, &mut ein_cur)?;
            discharge_rms_xin_ver(g_idx, &ch, sp.left_at_r, &mut online_claims);
            let (ws, wa) = GMaskExt10::build_spec_weights(&gm_specs, specs[0], &ch);
            online_claims[2].push(JointLinearClaimExt10::gmask_sum_claim(
                gm_limb_ids,
                &ws,
                sp.prf.gmask_sum,
            ));
            online_claims[2].push(JointLinearClaimExt10::hvzk_terminal_weld(
                Vec::new(),
                gm_limb_ids,
                &wa,
                rho,
                term.sub(eq_mle_ext10(&z_sq, &ch).mul(sp.left_at_r).mul(sp.left_at_r)),
            ));
        }
        {
            let sp = &receipt.sec_sec_proofs[ss_idx];
            ss_idx += 1;
            let z_p4 = z_tr.squeeze_ext10_vec(b"rmsp4_z", mr, true);
            let mslo = pull_init_eval(
                3,
                b + RGRP_MS_LO,
                z_p4.clone(),
                &mut init_cur,
                &mut online_claims,
            )?;
            let mshi = pull_init_eval(
                3,
                b + RGRP_MS_HI,
                z_p4.clone(),
                &mut init_cur,
                &mut online_claims,
            )?;
            let rn = pull_init_eval(
                3,
                b + RGRP_RNORM,
                z_p4.clone(),
                &mut init_cur,
                &mut online_claims,
            )?;
            let claim = mslo.add(mshi.scale_bb(8192)).sub(rn);
            let (rho, ch, term) = check_ein(claim, mr, 0, &z_p4, &sp.prf, &mut ein_cur)?;
            online_claims[3].push(JointLinearClaimExt10::point_eval(
                b + RGRP_POW4,
                ch.clone(),
                sp.left_at_r,
            ));
            let um_ev = pull_term_eval(
                3,
                b + RGRP_UMS,
                ch.clone(),
                &mut term_cur,
                &mut online_claims,
            )?;
            let (ws, wa) = GMaskExt10::build_spec_weights(&gm_specs, specs[1], &ch);
            online_claims[2].push(JointLinearClaimExt10::gmask_sum_claim(
                gm_limb_ids,
                &ws,
                sp.prf.gmask_sum,
            ));
            online_claims[2].push(JointLinearClaimExt10::hvzk_terminal_weld(
                Vec::new(),
                gm_limb_ids,
                &wa,
                rho,
                term.sub(eq_mle_ext10(&z_p4, &ch).mul(sp.left_at_r).mul(um_ev)),
            ));
        }
        {
            let sp = &receipt.sec_sec_proofs[ss_idx];
            ss_idx += 1;
            let z_p2 = z_tr.squeeze_ext10_vec(b"rmsp2_z", mr, true);
            let rm_ev = pull_init_eval(
                3,
                b + RGRP_RMLUT,
                z_p2.clone(),
                &mut init_cur,
                &mut online_claims,
            )?;
            let hp_ev = pull_init_eval(
                3,
                b + RGRP_HPOW2,
                z_p2.clone(),
                &mut init_cur,
                &mut online_claims,
            )?;
            let rr_ev = pull_init_eval(
                3,
                b + RGRP_RRHO,
                z_p2.clone(),
                &mut init_cur,
                &mut online_claims,
            )?;
            let claim = rm_ev.add(hp_ev).sub(rr_ev);
            let (rho, ch, term) = check_ein(claim, mr, 0, &z_p2, &sp.prf, &mut ein_cur)?;
            online_claims[3].push(JointLinearClaimExt10::point_eval(
                b + RGRP_POW2,
                ch.clone(),
                sp.left_at_r,
            ));
            let rlo = pull_term_eval(
                3,
                b + RGRP_RHO_LO,
                ch.clone(),
                &mut term_cur,
                &mut online_claims,
            )?;
            let rhi = pull_term_eval(
                3,
                b + RGRP_RHO_HI,
                ch.clone(),
                &mut term_cur,
                &mut online_claims,
            )?;
            let rho_ev = rlo.add(rhi.scale_bb(4096));
            let (ws, wa) = GMaskExt10::build_spec_weights(&gm_specs, specs[2], &ch);
            online_claims[2].push(JointLinearClaimExt10::gmask_sum_claim(
                gm_limb_ids,
                &ws,
                sp.prf.gmask_sum,
            ));
            online_claims[2].push(JointLinearClaimExt10::hvzk_terminal_weld(
                Vec::new(),
                gm_limb_ids,
                &wa,
                rho,
                term.sub(eq_mle_ext10(&z_p2, &ch).mul(sp.left_at_r).mul(rho_ev)),
            ));
        }
        {
            let sp = &receipt.sec_sec_proofs[ss_idx];
            ss_idx += 1;
            let z_xr = z_tr.squeeze_ext10_vec(b"rmsxr_z", mf, true);
            let uq_ev = pull_init_eval(
                3,
                b + RGRP_UQ9,
                z_xr.clone(),
                &mut init_cur,
                &mut online_claims,
            )?;
            let ru_ev = pull_init_eval(
                3,
                b + RGRP_RU,
                z_xr.clone(),
                &mut init_cur,
                &mut online_claims,
            )?;
            let act_r = eval_rms_group_act_mle(g_idx, &z_xr[cfg.log_d..]);
            let claim = uq_ev.scale_bb(2048).add(ru_ev).sub(act_r.scale_bb(1024));
            let (rho, ch, term) = check_ein(claim, mf, 0, &z_xr, &sp.prf, &mut ein_cur)?;
            discharge_rms_xin_ver(g_idx, &ch, sp.left_at_r, &mut online_claims);
            let r_row_pt = ch[cfg.log_d..].to_vec();
            let rlo = pull_term_eval(
                3,
                b + RGRP_RHO_LO,
                r_row_pt.clone(),
                &mut term_cur,
                &mut online_claims,
            )?;
            let rhi = pull_term_eval(
                3,
                b + RGRP_RHO_HI,
                r_row_pt,
                &mut term_cur,
                &mut online_claims,
            )?;
            let rho_ev = rlo.add(rhi.scale_bb(4096));
            let (ws, wa) = GMaskExt10::build_spec_weights(&gm_specs, specs[3], &ch);
            online_claims[2].push(JointLinearClaimExt10::gmask_sum_claim(
                gm_limb_ids,
                &ws,
                sp.prf.gmask_sum,
            ));
            online_claims[2].push(JointLinearClaimExt10::hvzk_terminal_weld(
                Vec::new(),
                gm_limb_ids,
                &wa,
                rho,
                term.sub(eq_mle_ext10(&z_xr, &ch).mul(sp.left_at_r).mul(rho_ev)),
            ));
        }
    }
    debug_assert_eq!(ss_idx, 29);
    debug_assert_eq!(ein_cur, 64);

    // Step F: Direct Zero-Round Linear Welds:
    {
        let z_dt = z_tr.squeeze_ext10_vec(b"emb_zdt", 14, true);
        let h0_ev = pull_init_eval(
            2,
            M2_H_CARRY,
            concat_pts(&[&z_dt, &bits_to_ext10(0, 5)]),
            &mut init_cur,
            &mut online_claims,
        )?;
        let eq_t = build_eq_table_lsb_ext10(&z_dt[10..14]);
        let scale_emb_bb = Ext10::from_bb((S_RES / S_W) as u32);
        let mut emb_terms = Vec::with_capacity(16);
        for (t, &tid) in receipt.prompt_tokens.iter().enumerate() {
            emb_terms.push((
                WST_EMBED,
                concat_pts(&[&z_dt[..10], &bits_to_ext10(tid as usize, 18)]),
                scale_emb_bb.mul(eq_t[t]),
            ));
        }
        weight_claims.push(PublicWeightClaim24L {
            terms: emb_terms,
            rhs: h0_ev,
        });
    }
    {
        let z_pad = z_tr.squeeze_ext10_vec(b"pad_zdt", 14, true);
        let g_pad = z_tr.squeeze_ext10(b"pad_gam", true);
        let mut terms_pad = Vec::with_capacity(22);
        let mut gp = Ext10::ONE;
        for b_idx in 25..32 {
            let pt = concat_pts(&[&z_pad, &bits_to_ext10(b_idx, 5)]);
            terms_pad.push(LinearTermExt10::PointEval {
                subtable: M2_H_IN,
                point: pt.clone(),
                weight: gp,
            });
            gp = gp.mul(g_pad);
            terms_pad.push(LinearTermExt10::PointEval {
                subtable: M2_H_CARRY,
                point: pt,
                weight: gp,
            });
            gp = gp.mul(g_pad);
        }
        for l_idx in 24..32 {
            let pt = concat_pts(&[&z_pad, &bits_to_ext10(l_idx, 5)]);
            terms_pad.push(LinearTermExt10::PointEval {
                subtable: M2_H_MID,
                point: pt,
                weight: gp,
            });
            gp = gp.mul(g_pad);
        }
        online_claims[2].push(JointLinearClaimExt10 {
            terms: terms_pad,
            rhs: Ext10::ZERO,
        });
    }
    {
        let z_weld = z_tr.squeeze_ext10_vec(b"xlayer_zweld", 19, true);
        online_claims[2].push(JointLinearClaimExt10 {
            terms: vec![
                LinearTermExt10::PointEval {
                    subtable: M2_H_IN,
                    point: z_weld.clone(),
                    weight: Ext10::ONE,
                },
                LinearTermExt10::PointEval {
                    subtable: M2_H_CARRY,
                    point: z_weld,
                    weight: Ext10::ONE.neg(),
                },
            ],
            rhs: Ext10::ZERO,
        });
    }
    {
        let z_r1 = z_tr.squeeze_ext10_vec(b"res1_z", 19, true);
        let hm_ev = pull_init_eval(2, M2_H_MID, z_r1.clone(), &mut init_cur, &mut online_claims)?;
        let eq_zl = build_eq_table_lsb_ext10(&z_r1[14..19]);

        let hin_val = next_init_raw(&mut init_cur)?;
        let hin_terms: Vec<LinearTermExt10> = (0..24)
            .map(|l| LinearTermExt10::PointEval {
                subtable: M2_H_IN,
                point: concat_pts(&[&z_r1[..14], &bits_to_ext10(l, 5)]),
                weight: eq_zl[l],
            })
            .collect();
        online_claims[2].push(JointLinearClaimExt10 {
            terms: hin_terms,
            rhs: hin_val,
        });

        let gdn_val = next_init_raw(&mut init_cur)?;
        let gdn_terms: Vec<LinearTermExt10> = GDN_LAYER_INDICES
            .iter()
            .enumerate()
            .map(|(g, &l)| LinearTermExt10::PointEval {
                subtable: M0_ATTN_OUT,
                point: concat_pts(&[&z_r1[..14], &bits_to_ext10(g, 5)]),
                weight: eq_zl[l],
            })
            .collect();
        online_claims[0].push(JointLinearClaimExt10 {
            terms: gdn_terms,
            rhs: gdn_val,
        });

        let gqa_val = next_init_raw(&mut init_cur)?;
        let gqa_terms: Vec<LinearTermExt10> = GQA_LAYER_INDICES
            .iter()
            .enumerate()
            .map(|(q, &l)| LinearTermExt10::PointEval {
                subtable: M1_ATTN_OUT,
                point: concat_pts(&[&z_r1[..14], &bits_to_ext10(q, 3)]),
                weight: eq_zl[l],
            })
            .collect();
        online_claims[1].push(JointLinearClaimExt10 {
            terms: gqa_terms,
            rhs: gqa_val,
        });

        if hm_ev != hin_val.add(gdn_val).add(gqa_val) {
            return Err("layer residual add h_mid == h_in + attn_out failed".into());
        }
    }
    {
        let z_r2 = z_tr.squeeze_ext10_vec(b"res2_z", 19, true);
        let eq_zl = build_eq_table_lsb_ext10(&z_r2[14..19]);
        let mut terms_r2 = Vec::with_capacity(26);
        for (l, &eq_l) in eq_zl[..24].iter().enumerate() {
            terms_r2.push(LinearTermExt10::PointEval {
                subtable: M2_H_CARRY,
                point: concat_pts(&[&z_r2[..14], &bits_to_ext10(l + 1, 5)]),
                weight: eq_l,
            });
        }
        terms_r2.push(LinearTermExt10::PointEval {
            subtable: M2_H_MID,
            point: z_r2.clone(),
            weight: Ext10::ONE.neg(),
        });
        terms_r2.push(LinearTermExt10::PointEval {
            subtable: M2_MLP_OUT,
            point: z_r2,
            weight: Ext10::ONE.neg(),
        });
        online_claims[2].push(JointLinearClaimExt10 {
            terms: terms_r2,
            rhs: Ext10::ZERO,
        });
    }
    let half_ext = Ext10::from_bb(INV2_BB);
    for (g_idx, cfg) in RMS_CFGS.iter().enumerate() {
        let b = cfg.grp * RGRP_STRIDE;
        let mb = cfg.log_d - 4 + cfg.m_row;
        let mr = cfg.m_row;
        let n_blk = 1u32 << (cfg.log_d - 4);
        let div_ms = (1u32 << cfg.log_d) / 32;

        let z_kr = z_tr.squeeze_ext10_vec(b"rmsb_z", mb, true);
        let z_sq_half = concat_pts(&[&[half_ext; 4], &z_kr]);
        online_claims[3].push(JointLinearClaimExt10 {
            terms: vec![
                LinearTermExt10::PointEval {
                    subtable: b + RGRP_SQLO,
                    point: z_sq_half.clone(),
                    weight: Ext10::from_bb(16),
                },
                LinearTermExt10::PointEval {
                    subtable: b + RGRP_SQHI,
                    point: z_sq_half,
                    weight: Ext10::from_bb(16 * 8192),
                },
                LinearTermExt10::PointEval {
                    subtable: b + RGRP_B128_LO,
                    point: z_kr.clone(),
                    weight: Ext10::from_bb(32).neg(),
                },
                LinearTermExt10::PointEval {
                    subtable: b + RGRP_B128_HI,
                    point: z_kr.clone(),
                    weight: Ext10::from_bb(32 * 8192).neg(),
                },
                LinearTermExt10::PointEval {
                    subtable: b + RGRP_RB128,
                    point: z_kr,
                    weight: Ext10::ONE.neg(),
                },
            ],
            rhs: Ext10::ZERO,
        });

        let z_ms = z_tr.squeeze_ext10_vec(b"rmsms_z", mr, true);
        let halfs_k = vec![half_ext; cfg.log_d - 4];
        let z_b_half = concat_pts(&[&halfs_k, &z_ms]);
        let act_r = eval_rms_group_act_mle(g_idx, &z_ms);
        online_claims[3].push(JointLinearClaimExt10 {
            terms: vec![
                LinearTermExt10::PointEval {
                    subtable: b + RGRP_B128_LO,
                    point: z_b_half.clone(),
                    weight: Ext10::from_bb(n_blk),
                },
                LinearTermExt10::PointEval {
                    subtable: b + RGRP_B128_HI,
                    point: z_b_half,
                    weight: Ext10::from_bb(n_blk * 8192),
                },
                LinearTermExt10::PointEval {
                    subtable: b + RGRP_MS_LO,
                    point: z_ms.clone(),
                    weight: Ext10::from_bb(div_ms).neg(),
                },
                LinearTermExt10::PointEval {
                    subtable: b + RGRP_MS_HI,
                    point: z_ms.clone(),
                    weight: Ext10::from_bb(div_ms * 8192).neg(),
                },
                LinearTermExt10::PointEval {
                    subtable: b + RGRP_RMS,
                    point: z_ms,
                    weight: Ext10::ONE.neg(),
                },
            ],
            rhs: act_r.scale_bb(div_ms).neg(),
        });

        let z_dr = z_tr.squeeze_ext10_vec(b"rmsdr_z", mr, true);
        online_claims[3].push(JointLinearClaimExt10 {
            terms: vec![
                LinearTermExt10::PointEval {
                    subtable: b + RGRP_POW2,
                    point: z_dr.clone(),
                    weight: Ext10::ONE,
                },
                LinearTermExt10::PointEval {
                    subtable: b + RGRP_RRHO,
                    point: z_dr.clone(),
                    weight: Ext10::ONE.neg(),
                },
                LinearTermExt10::PointEval {
                    subtable: b + RGRP_DIFF_RHO,
                    point: z_dr,
                    weight: Ext10::ONE.neg(),
                },
            ],
            rhs: Ext10::ONE,
        });
    }
    {
        let z13 = z_tr.squeeze_ext10_vec(b"spin_z", 13, true);
        let spin_ev = pull_init_eval(0, M0_SP_IN, z13.clone(), &mut init_cur, &mut online_claims)?;
        let a_ev = pull_init_eval(0, M0_A_PROJ, z13.clone(), &mut init_cur, &mut online_claims)?;
        let dt_ev = next_init_raw(&mut init_cur)?;
        let dt_pt = concat_pts(&[&z13[..4], &z13[8..13]]);
        weight_claims.push(PublicWeightClaim24L::point_eval(WST_GDN_DT, dt_pt, dt_ev));
        if spin_ev != a_ev.add(dt_ev) {
            return Err("GDN SP_IN == A_PROJ + DT_BIAS failed".into());
        }

        let z_gd = z_tr.squeeze_ext10_vec(b"gmd_z", 13, true);
        let (zh, zj, zg) = (&z_gd[..4], &z_gd[4..8], &z_gd[8..13]);
        let eq_zj = build_eq_table_lsb_ext10(zj);
        let d_terms: Vec<LinearTermExt10> = (0..16)
            .map(|j| {
                let jb = bits_to_ext10(j, 4);
                LinearTermExt10::PointEval {
                    subtable: M0_GAMMA,
                    point: concat_pts(&[zh, &jb, &jb, zg]),
                    weight: eq_zj[j],
                }
            })
            .collect();
        online_claims[0].push(JointLinearClaimExt10 {
            terms: d_terms,
            rhs: eval_lt_const_mle(zg, NUM_GDN_LAYERS).scale_bb(512),
        });
    }
    {
        let z10 = z_tr.squeeze_ext10_vec(b"smrow_z", 10, true);
        let z14_half = concat_pts(&[&[half_ext; 4], &z10]);
        online_claims[1].push(JointLinearClaimExt10 {
            terms: vec![LinearTermExt10::PointEval {
                subtable: M1_SEL_MAX,
                point: z14_half.clone(),
                weight: Ext10::from_bb(16),
            }],
            rhs: eval_lt_const_mle(&z10[7..10], NUM_GQA_LAYERS),
        });
        online_claims[1].push(JointLinearClaimExt10 {
            terms: vec![
                LinearTermExt10::PointEval {
                    subtable: M1_E_SM,
                    point: z14_half,
                    weight: Ext10::from_bb(16),
                },
                LinearTermExt10::PointEval {
                    subtable: M1_Z_SM,
                    point: z10.clone(),
                    weight: Ext10::ONE.neg(),
                },
            ],
            rhs: Ext10::ZERO,
        });
        online_claims[1].push(JointLinearClaimExt10 {
            terms: vec![
                LinearTermExt10::PointEval {
                    subtable: M1_Z_SM,
                    point: z10.clone(),
                    weight: Ext10::ONE,
                },
                LinearTermExt10::PointEval {
                    subtable: M1_Z_SM_M1,
                    point: z10.clone(),
                    weight: Ext10::ONE.neg(),
                },
            ],
            rhs: eval_lt_const_mle(&z10[7..10], NUM_GQA_LAYERS),
        });
    }

    if init_cur != init_slice.len() || term_cur != term_slice.len() {
        return Err("unused linear_point_evals entries in receipt".into());
    }

    tr.add_oracle_calls(z_tr.oracle_calls() - base_z_oracle);
    absorb_terminal_einsum_batch(
        &mut tr,
        term_slice,
        &receipt.weight_matmul_proofs,
        &receipt.sec_sec_proofs,
    );

    // Step G: Verify `WeightModelRoot24L` WHIR opening + 4-Matrix Joint Online ZK WHIR Batch!
    let pub_merkle_h = verify_public_weight_whir_24l(
        &receipt.model_root.weight_whir_root,
        &pub_w_shape,
        &weight_claims,
        &receipt.weight_whir_proof,
        &mut tr,
    )?;
    let onl_merkle_h = verify_online_whir_batch_24l(
        &receipt.online_tree_nonce,
        &receipt.online_joint_root,
        &shapes,
        [
            &online_claims[0],
            &online_claims[1],
            &online_claims[2],
            &online_claims[3],
        ],
        &receipt.online_whir_proof,
        &mut tr,
    )?;

    // Enforce Composed `[CDHZ25]` / `[DKT26]` Soundness Invariants (`>= 265`b RBR, `>= 128`b QROM, `k < 512`, `q_V + k <= 32768`):
    let actual_rounds = tr.interactive_rounds();
    if actual_rounds != FULL_24L_EXPECTED_INTERACTIVE_ROUNDS || actual_rounds >= 512 {
        return Err(format!(
            "unexpected Fiat-Shamir interactive round count {actual_rounds} (expected {FULL_24L_EXPECTED_INTERACTIVE_ROUNDS} < 512)"
        ));
    }
    let q_verifier = tr.oracle_calls() + pub_merkle_h + onl_merkle_h;
    if q_verifier + actual_rounds > 32_768 {
        return Err(format!(
            "verifier random-oracle query budget q_V + k = {} > 32768",
            q_verifier + actual_rounds
        ));
    }
    let total_online_claims: usize = online_claims.iter().map(|v| v.len()).sum();
    let range_dims: Vec<(usize, usize)> = range_plans.iter().map(|p| (p.m_wit, p.m_tab)).collect();
    let lut_dims_and_cols = [
        (23usize, 15usize, 2usize),
        (19, 15, 2),
        (15, 15, 2),
        (15, 15, 2),
        (17, 17, 5),
    ];
    let es_rounds: Vec<usize> = gm_specs.iter().map(|s| s.num_rounds).collect();
    let summary = compute_full_24l_composed_soundness(
        &range_dims,
        &lut_dims_and_cols,
        &es_rounds,
        weight_claims.len(),
        total_online_claims,
        actual_rounds,
    );
    if summary.composed_union_rbr_bits < 265_000
        || summary.worst_round_rbr_bits < 265_000
        || summary.qrom_work_bits < 128_000
        || summary.classical_work_bits < 190_000
    {
        return Err(format!(
            "ZK1 composed soundness budget violation: {summary:?}"
        ));
    }

    Ok(())
}
