"""All workload kernels, by name."""
from .kernels import c127_gl_gemm, c127_hoisted_ks, freivalds, mxfp4, rns_ntt, sumcheck, sumcheck_ext5

KERNELS = {
    k["name"]: k
    for mod in (mxfp4, rns_ntt, sumcheck, freivalds, c127_gl_gemm, c127_hoisted_ks, sumcheck_ext5)
    for k in mod.KERNELS
}
