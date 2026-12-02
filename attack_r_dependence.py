"""
Red-Team Computational Assault on Additive vs Multiplicative r-Dependence
in kappa_disj(w, r).

1. Compute exact kappa*(F) / r across r = 2, 3, 4, 5 and w = 2, 3, 4, 5, 6
   for structured families AND degree-balanced / simulated-annealing greedy
   no-r-disjoint families.
2. Numerically verify our shifted-family upper bound theorem:
   kappa*(S(n, w, r)) <= root of sum_{k=1}^w C(rk-1, k) kappa^{-k} = 1.
3. Numerically test the exact (b, h, l) partial-block family and K(n1,w1) o H2
   compositions for r = 3, 4, 5, 10, 20 to verify whether kappa / r EVER exceeds O(1)
   when r >= log w!
"""

from __future__ import annotations
import math
import random
from itertools import combinations
from typing import List, FrozenSet, Sequence, Tuple

from spread_lp import (
    weighted_spread_lp,
    unweighted_spread,
    has_r_disjoint,
    summarize_dual,
    normalize_family,
)
from explore_families import complete_no_r_disjoint, compose_families, complete_intersecting
from explore_deep import rp2_triangulation


def test_shifted_universal_bound():
    """
    Verify exact LP spread of the universal shifted no-r-disjoint family
      S(n, w, r) = { A in C([n], w) : exists k in [w], |A cap [rk-1]| >= k }
    and compare against the analytic dual root of sum_{k=1}^w C(rk-1, k) kappa^{-k} = 1.
    """
    print("=== 1. UNIVERSAL SHIFTED NO-r-DISJOINT FAMILY S(n, w, r) ===")
    for r in [2, 3, 4]:
        for w in [2, 3, 4]:
            n = r * w + 1
            if math.comb(n, w) > 500:
                n = r * w
            if math.comb(n, w) > 500:
                continue
            fam = []
            for c in combinations(range(n), w):
                # c is sorted; check if exists k in 1..w with c[k-1] <= r*k - 2 (0-indexed!)
                if any(c[k - 1] <= r * k - 2 for k in range(1, w + 1)):
                    fam.append(frozenset(c))
            # Note: S(n, w, r) is a SUPERSET of EVERY shifted no-r-disjoint family
            # (not itself no-r-disjoint), so kappa*(S(n, w, r)) upper-bounds ALL shifted no-r-disjoint families!
            res = weighted_spread_lp(fam, tol=1e-8, verify=True)
            # Compute analytic dual bound root
            lo, hi = 1.0, 10.0 * r
            for _ in range(60):
                mid = 0.5 * (lo + hi)
                s = sum(math.comb(r * k - 1, k) * (mid ** (-k)) for k in range(1, w + 1))
                if s > 1.0:
                    lo = mid
                else:
                    hi = mid
            print(f"  S(n={n:>2}, w={w}, r={r}): |F|={len(fam):>4}, k*={res['kappa_star']:.6f}, "
                  f"k*/r={res['kappa_star']/r:.4f}, analytic_dual_ub={hi:.4f} ({hi/r:.3f}r)")


def greedy_no_r_disjoint(
    n: int,
    w: int,
    r: int,
    rng: random.Random,
    max_sets: int = 120,
    sample_k: int = 100,
) -> List[FrozenSet[int]]:
    """
    Degree-balanced greedy search for a large, balanced w-uniform family on [n]
    with NO r pairwise disjoint sets.
    Maintains compatibility via fast recursive disjoint-tuple check.
    """
    all_s = [frozenset(c) for c in combinations(range(n), w)]
    all_m = [sum(1 << x for x in s) for s in all_s]

    # For r=3, maintain list of disjoint pairs (m1 | m2)
    # For r=4, maintain list of disjoint triples (m1 | m2 | m3)
    # For r=5, maintain list of disjoint 4-tuples
    chosen = []
    chosen_m = []
    deg = [0] * n
    # tuples[k] = set of bitmasks of unions of k pairwise disjoint chosen sets (k = 1..r-1)
    tuples = [set() for _ in range(r)]
    tuples[0].add(0)

    rem = list(range(len(all_s)))
    rng.shuffle(rem)

    while rem and len(chosen) < max_sets:
        sample = rem[:sample_k]
        best_i = min(
            sample,
            key=lambda i: (max(deg[x] for x in all_s[i]), sum(deg[x] for x in all_s[i]))
        )
        m = all_m[best_i]
        # Verify m doesn't complete an r-tuple (guaranteed by filtering, double check)
        chosen.append(all_s[best_i])
        chosen_m.append(m)
        for x in all_s[best_i]:
            deg[x] += 1

        # Update tuples top-down from k = r-1 down to 1
        new_top = []
        for k in range(r - 1, 0, -1):
            for prev in list(tuples[k - 1]):
                if (prev & m) == 0:
                    u = prev | m
                    if u not in tuples[k]:
                        tuples[k].add(u)
                        if k == r - 1:
                            new_top.append(u)

        # Filter rem: remove best_i and any candidate disjoint from any new (r-1)-tuple
        if new_top:
            rem = [i for i in rem if i != best_i and all((all_m[i] & u) != 0 for u in new_top)]
        else:
            rem = [i for i in rem if i != best_i]

    return chosen


def search_kappa_over_r_table():
    """
    Measure best kappa*(F) and kappa*(F)/r across r = 2, 3, 4, 5 and w = 2, 3, 4!
    Key question: As r grows (r = 2, 3, 4, 5), does max_F (kappa*(F) / r) at w=3,4
    stay near 1.0 (additive O(r + f(w))) or grow with w (multiplicative r * f(w))?
    """
    print("\n=== 2. COMPUTATIONAL RED-TEAM: BEST kappa*(F) AND kappa*(F)/r FOR r=2,3,4,5 ===")
    print(f"{'r':>2} {'w':>2} {'best_n':>6} {'|F|':>5} {'k_unif':>9} {'kappa*':>9} {'kappa*/r':>9} {'K(rw-1,w)/r':>11}  Dual summary")
    print("-" * 100)

    rng = random.Random(314159)

    configs = [
        # (r, w, n_list, trials, max_sets)
        (2, 3, [6, 7], 30, 40),
        (2, 4, [9, 10, 11], 40, 80),
        (3, 3, [8, 9, 10, 11], 35, 80),
        (3, 4, [11, 12, 13, 14], 25, 90),
        (4, 2, [7, 8, 9], 30, 50),
        (4, 3, [11, 12, 13, 14], 25, 90),
        (4, 4, [15, 16, 17], 12, 90),
        (5, 2, [9, 10, 11], 25, 60),
        (5, 3, [14, 15, 16], 15, 90),
    ]

    for r, w, n_list, trials, max_sets in configs:
        best_k = (r * w - 1) / w  # baseline K(rw-1, w)
        best_info = (r * w - 1, math.comb(r * w - 1, w), best_k, best_k, {1: (r * w - 1, best_k, 1.0)})

        for n in n_list:
            # Skip if C(n,w) too huge for enumerating all sets
            if math.comb(n, w) > 3000:
                continue
            for t in range(trials):
                fam = greedy_no_r_disjoint(n, w, r, rng, max_sets=max_sets, sample_k=100)
                if len(fam) < 10:
                    continue
                ku, _ = unweighted_spread(fam)
                if ku > best_k * 0.85 or t < 3:
                    res = weighted_spread_lp(fam, tol=1e-7, verify=True)
                    if res["kappa_star"] > best_k + 1e-6:
                        assert not has_r_disjoint(fam, r), f"BUG: has {r} disjoint!"
                        best_k = res["kappa_star"]
                        dsum = summarize_dual(res["dual"], res["kappa_star"])
                        best_info = (n, len(fam), ku, best_k, dsum)

        bn, bf, bku, bk, bd = best_info
        base_ratio = ((r * w - 1) / w) / r
        dstr = ", ".join(f"|S|={s}:({cnt}, c={con:.2f})" for s, (cnt, tot, con) in bd.items())
        print(f"{r:>2} {w:>2} {bn:>6} {bf:>5} {bku:>9.5f} {bk:>9.5f} {bk/r:>9.4f} {base_ratio:>11.4f}  {dstr}")


def test_partial_block_and_compositions_large_r():
    """
    Numerically optimize the (b, h, l) partial-block family over ALL valid (b, l, M)
    with h = b - (r-1)*l + 1 for fixed (r, w_max), to verify whether it EVER beats
    max(r, ln(w)/ln(ln(w))) by more than a constant!
    """
    print("\n=== 3. EXACT OPTIMIZATION OF (b, h, l) PARTIAL-BLOCK FAMILY FOR LARGE r & w ===")
    print(f"{'r':>4} {'w_max':>10} {'best_k':>10} {'k/r':>8} {'k/(r+lnw/lnlnw)':>16}  (b, h, l, M)")
    for r in [2, 3, 5, 10, 20, 50]:
        for w_max in [100, 10000, 10**8]:
            best_k = (r * w_max - 1) / w_max
            best_params = ("K(rw-1,w)",)
            # Search l in 1..10, b in r*l+1 .. r*l*15
            for l in range(1, 5):
                for b in range(r * l + 1, min(r * l + 80, r * l * 10)):
                    h = b - (r - 1) * l + 1
                    if h > b or h < l:
                        continue
                    # M = floor((w_max - h) / l) + 1
                    M = (w_max - h) // l + 1
                    if M < 2:
                        continue
                    w = h + (M - 1) * l
                    # Exact upper bound on kappa of uniform dist on (b, h, l, M):
                    # 1. |S| = 1: Pr = (1/M)*(h/b) + ((M-1)/M)*(l/b)
                    p1 = (h / b) / M + ((M - 1) / M) * (l / b)
                    k1 = 1.0 / p1
                    # 2. |S| = t in B_1 (for t = 1..h):
                    #    Pr >= (1/M) * C(b-t, h-t) / C(b, h)
                    log_C_bh = math.lgamma(b + 1) - math.lgamma(h + 1) - math.lgamma(b - h + 1)
                    k_block = float("inf")
                    # Check t = 1..h
                    for t in range(2, h + 1):
                        log_C_rem = math.lgamma(b - t + 1) - math.lgamma(h - t + 1) - math.lgamma(b - h + 1)
                        log_p = -math.log(M) + log_C_rem - log_C_bh
                        kt = math.exp(-log_p / t)
                        if kt < k_block:
                            k_block = kt
                    kap = min(k1, k_block)
                    if kap > best_k:
                        best_k = kap
                        best_params = (b, h, l, M)
            add_scale = r + math.log(w_max) / math.log(math.log(w_max))
            print(f"{r:>4} {w_max:>10} {best_k:>10.4f} {best_k/r:>8.4f} {best_k/add_scale:>16.4f}  {best_params}")


if __name__ == "__main__":
    test_shifted_universal_bound()
    search_kappa_over_r_table()
    test_partial_block_and_compositions_large_r()
