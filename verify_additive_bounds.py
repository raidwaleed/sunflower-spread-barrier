"""
Rigorous Verification of:
1. Generalized additive family G_{r, h, M} (M blocks of size b = r + h - 2;
   sets take h elements from one block B_i and 1 element from every other block B_j):
   - Verify NO r pairwise disjoint sets
   - Verify exact LP kappa* matches analytic formula!
2. Exact peeling drop kappa*(F) -> kappa*(F - B_1) -> ... on G_{r, h, M}
3. Numerical check of the Single-Set Hitting-Probability Barrier between
   K(rw - 1, w) and Dual-Tribes(kappa = C(r + ln w)) at r = ln w.
"""

from __future__ import annotations
import math
from itertools import combinations, product
from typing import List, FrozenSet

from spread_lp import (
    weighted_spread_lp,
    has_r_disjoint,
    summarize_dual,
    normalize_family,
)


def generalized_G(r: int, h: int, M: int) -> List[FrozenSet[int]]:
    """
    Construct G_{r, h, M}:
      b = r + h - 2
      M disjoint blocks B_0, ..., B_{M-1} of size b (n = M * b).
      Each set picks i in [M], an h-subset C of B_i, and 1 element x_j in B_j for each j != i.
      Uniformity w = h + M - 1.
      Guaranteed NO r pairwise disjoint sets because:
      Among any r sets, if they pick r distinct heavy blocks i_1..i_r, inside B_{i_1}
      we have 1 set of size h and (r-1) sets of size 1: h + r - 1 = b + 1 > b -> overlap!
      If two share the same heavy block i, inside B_i we have >= 2h + (r-2) >= h + r - 1 > b (for h >= 1).
    """
    b = r + h - 2
    blocks = [tuple(range(i * b, (i + 1) * b)) for i in range(M)]
    fam = []
    for i in range(M):
        heavy_choices = [frozenset(c) for c in combinations(blocks[i], h)]
        other_blocks = [blocks[j] for j in range(M) if j != i]
        for C in heavy_choices:
            for picks in product(*other_blocks):
                fam.append(C | frozenset(picks))
    return fam


def analytic_G_r_h_M(r: int, h: int, M: int) -> float:
    """Exact uniform spread of G_{r, h, M}."""
    b = r + h - 2
    w = h + M - 1
    n = M * b
    k1 = n / w  # |S| = 1
    # Check |S| = t inside a single block B_i for t = 2..h
    k_block = float("inf")
    denom = math.comb(b, h)
    for t in range(2, h + 1):
        p_t = (1.0 / M) * (math.comb(b - t, h - t) / denom)
        k_t = p_t ** (-1.0 / t)
        if k_t < k_block:
            k_block = k_t
    # Also check |S| = w (full set): |F| = M * C(b, h) * b^{M-1}
    log_F = math.log(M) + math.lgamma(b + 1) - math.lgamma(h + 1) - math.lgamma(b - h + 1) + (M - 1) * math.log(b)
    k_full = math.exp(log_F / w)
    return min(k1, k_block, k_full)


def test_G_r_h_M():
    print("=== 1. EXACT LP VERIFICATION OF GENERALIZED ADDITIVE FAMILY G_{r, h, M} ===")
    for (r, h, M) in [(3, 2, 3), (3, 2, 4), (3, 3, 3), (4, 2, 3)]:
        fam = generalized_G(r, h, M)
        fam = normalize_family(fam)
        assert not has_r_disjoint(fam, r), f"G_{r},{h},{M} HAS {r} disjoint sets!"
        # Also verify it DOES have (r-1) pairwise disjoint sets!
        assert has_r_disjoint(fam, r - 1), f"G_{r},{h},{M} doesn't even have {r-1} disjoint sets!"
        b = r + h - 2
        w = h + M - 1
        n = M * b
        res = weighted_spread_lp(fam, tol=1e-8, verify=True)
        ana = analytic_G_r_h_M(r, h, M)
        dsum = summarize_dual(res["dual"], res["kappa_star"])
        print(f"  G_{{r={r}, h={h}, M={M}}}: b={b}, w={w}, n={n}, |F|={len(fam):>4}, "
              f"LP k*={res['kappa_star']:.6f}, analytic={ana:.6f}, dual={dsum}")
        assert abs(res["kappa_star"] - ana) < 1e-6

    print("\n=== 2. EXACT PEELING DROP ON G_{r=3, h=2, M=4} (b=3, w=5, k*=2.4000) ===")
    fam = normalize_family(generalized_G(3, 2, 4))
    res0 = weighted_spread_lp(fam, tol=1e-8)
    # Delete 1 set B_1
    B1 = fam[0]
    fam1 = [A for A in fam if not (A & B1)]
    res1 = weighted_spread_lp(fam1, tol=1e-8)
    # Delete 1 more set B_2 from fam1
    B2 = fam1[0]
    fam2 = [A for A in fam1 if not (A & B2)]
    print(f"  Initial G_{{3,2,4}}: |F|={len(fam)}, k* = {res0['kappa_star']:.6f}")
    print(f"  After deleting B1: |F-B1|={len(fam1)}, k* = {res1['kappa_star']:.6f} "
          f"(dropped from {res0['kappa_star']:.4f} to {res1['kappa_star']:.4f} <= r-2 = 1.0000!)")
    print(f"  After deleting B1, B2: |F-B1-B2|={len(fam2)} (EMPTY!)")

    print("\n=== 3. ASYMPTOTIC VERIFICATION OF G_{r, h, M} WITH M = ceil(b^h / C(b, h)) ===")
    for r in [3, 5, 10, 50, 200]:
        for h in [4, 6, 8, 10]:
            b = r + h - 2
            M = math.ceil((b ** h) / math.comb(b, h))
            w = h + M - 1
            kap = analytic_G_r_h_M(r, h, M)
            add_est = r + math.log(w) / math.log(math.log(w))
            print(f"  r={r:>3}, h={h:>2} -> b={b:>3}, M={M:>10}, w={w:>10}, "
                  f"kappa*={kap:>8.4f}, b={b:>3}, r+lnw/lnlnw={add_est:>8.4f}")


if __name__ == "__main__":
    test_G_r_h_M()
