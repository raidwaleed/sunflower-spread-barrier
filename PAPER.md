# Additive vs. Multiplicative Spread Bounds for Families Without $r$ Pairwise Disjoint Sets

**Research Note & Formalization Report**  
*Status:* Exploratory mathematical & computational research note with machine-checked Lean 4 formalizations and exact LP/dual verifications.  
*Disclosure:* This research note, its accompanying Python LP/verification scripts, and the Lean 4 formalization were developed with AI assistance (Antigravity / Gemini) under human research direction, with all stated computational results verified by exact HiGHS LP solves and all Lean-tagged theorems machine-checked by Lean 4.36.0 + Mathlib v4.36.0 with zero `sorry`s and standard axioms only.

---

## Abstract

We investigate the **Disjoint-Sets Spread Problem** $\kappa_{\mathrm{disj}}(w, r)$ — the maximum spread $\kappa$ of a $w$-uniform (or $w$-bounded) set family $\mathcal{F}$ containing no $r$ pairwise disjoint sets — which forms the core bottleneck in the Alweiss–Lovett–Wu–Zhang (ALWZ) / Rao / Tao / Bell–Chueluecha–Warnke (BCW) spread-link reduction for the Erdős–Rado Sunflower Conjecture. While BCW (2021) establishes the best known upper bound $\kappa_{\mathrm{disj}}(w, r) = O(r \log w)$ (yielding sunflower bound $(C r \log w)^w$), any proof of an additive bound $\kappa_{\mathrm{disj}}(w, r) = O(r + \log w)$ would resolve the Erdős–Rado Sunflower Conjecture $(C r)^w$ for all $r \ge \log w$.

Through combined exact linear programming (with dual witness extraction), extremal constructions, and formal proof development, we establish six rigorous results:

1. **Theorem 1 (Generalized Additive Lower Bound — Lean-verified):** Explicit $w$-uniform families $\mathcal{G}_{r, h, M}$ with no $r$ pairwise disjoint sets achieving exact primal = dual spread $\kappa^*(\mathcal{G}_{r, h, M}) = \frac{M(r+h-2)}{M+h-1} = r + (1 - o(1))\frac{\ln w}{\ln \ln w}$ (for $r=2$, $\mathcal{G}_{s, s^s}$ refutes $\kappa_{\mathrm{disj}}(w, 2) = O(1)$ and embeds nonlinearly into the complete $w$-partite hypergraph $[s]^w$, whereas every linear intersecting code in $\mathbb{F}_q^w$ has $\kappa^* \le q^{1/(q-1)} \le 2$).
2. **Theorem 2 (Universal Shifted Upper Bound — Lean-verified):** Every shifted (left-compressed) $w$-uniform family with no $r$ pairwise disjoint sets satisfies $\kappa^*(\mathcal{F}) < 2 e r$ (and $\kappa^*(\mathcal{F}) < 9/2 = 4.5$ for $r = 2$, matching the exact root of the infinite shifted dual series) — purely $O(r)$ with zero $\log w$ dependence.
3. **Theorem 3 (Small-$w$ Exact Optima, Padding, and $r=3$ Records — partially Lean-verified):** $\kappa_{\mathrm{disj}}^{\mathrm{unif}}(w, r) = \kappa_{\mathrm{disj}}^{\mathrm{bounded}}(w, r)$ is monotone non-decreasing in $w$ (Lean-verified $+1$-padding step); $\kappa_{\mathrm{disj}}(3, 2) = 2$ via the 6-vertex, 10-set $\mathbb{R}P^2$ triangulation (Lean-verified lower bound + Füredi 1981 upper bound); $\kappa_{\mathrm{disj}}(2, 3) = 2.5$ via $K_5$ + Tutte–Berge; and $K(4,3)^{\circ d} \circ K(5,2)$ beats $\kappa = 3$ at $w = 6$ ($\kappa^* = 10/3$) and $\kappa = 4$ at $w = 18$ ($\kappa^* = 4.041$), converging to $\sqrt{20} \approx 4.472$.
4. **Theorem 4 ($r$-Wise Intersecting Spread Dichotomy — upper bound Lean-verified):** Every $r$-wise intersecting $w$-uniform family satisfies $\kappa^*(\mathcal{B}) \le w^{1/(r-1)}$ (hence $\kappa^* \le e + o(1)$ for all $r \ge \ln w$, blocking multiplicative amplification via $\mathcal{B}_r \circ K(2r-1, 2)$), yet for every fixed $r \ge 2$ the maximum spread diverges ($\kappa_{3\text{-wise}}(w) \ge (1 - o(1))\frac{\ln\ln w}{\ln\ln\ln w}$).
5. **Theorem 5 (Single-Set Hitting-Probability Meta-Barrier — proved + numerically verified):** No proof that deduces $r$ pairwise disjoint sets solely from the single-set hitting probability curve $p \mapsto \Pr_{W \sim \mathrm{Bin}(n, p)}[\exists A \in \mathcal{F},\, A \subseteq W]$ (at any or all $p \in [0, 1]$) can prove $\kappa_{\mathrm{disj}}(w, r) = O(r + \log w)$ or even $o(r \log w)$ at $r = \ln w$.
6. **Theorem 6 (LP-Duality Spread-Subsampling Lemma — proved):** For $V \sim \mathrm{Bin}(n, p)$ with $\kappa p \ge 2 C_{\mathrm{SL}} \kappa' \ln w$, $\Pr_V[\kappa^*(\mathcal{F}[V]) \ge \kappa'] \ge \frac{1}{2}$; removing the $\ln w$ slack would reduce the full conjecture $\kappa_{\mathrm{disj}}(w, r) = O(r + \ln w)$ to the single diagonal case $r = \ln w$.

### Verification & Status Ledger

| Result | Mathematical Status | Verification Artifact |
|---|---|---|
| Theorem 1 ($\mathcal{G}_{r, h, M}$, $\mathcal{G}_{s, s^s}$, unbounded $\kappa_{\mathrm{disj}}(w, 2)$) | **Proved & Machine-Checked** | `lean/SunflowerSpread/AdditiveLowerBound.lean`, `verify_constructions.py`, `verify_additive_bounds.py` |
| Theorem 1b ($w$-partite code $\mathcal{C}_{s,s^s,s} \subseteq [s]^w$ & linear code bound $\le 2$) | **Proved + LP-verified (small params)** | `verify_constructions.py` |
| Theorem 2 (Shifted no-$r$-disjoint $\kappa^* < 2er$, $r=2$: $\kappa^* < 9/2 = 4.5$) | **Proved & Machine-Checked** | `lean/SunflowerSpread/ShiftedUpperBound.lean`, `attack_r_dependence.py` |
| Theorem 3a ($+1$-Padding/Monotonicity & $\mathbb{R}P^2$ $\kappa^* \ge 2$) | **Proved & Machine-Checked** | `lean/SunflowerSpread/PaddingAndRP2.lean`, `verify_constructions.py` |
| Theorem 3b ($\kappa_{\mathrm{disj}}(3,2)=2$, $\kappa_{\mathrm{disj}}(2,3)=2.5$, $K(4,3)^{\circ d} \circ K(5,2)$) | **Proved (paper + Füredi 1981 / Tutte–Berge) + LP/DP-verified** | `explore_deep.py`, `verify_rwise_and_subsampling.py` |
| Theorem 4a ($r$-wise intersecting $\kappa^{r-1} \le w$) | **Proved & Machine-Checked** | `lean/SunflowerSpread/RWiseIntersecting.lean` |
| Theorem 4b (Fixed-$r$ diverging $r$-wise intersecting block-lift) | **Proved + LP-verified (small params)** | `verify_rwise_and_subsampling.py` |
| Theorem 5 (Single-Set Hitting-Probability Meta-Barrier) | **Proved + Numerically Verified** | `verify_rwise_and_subsampling.py` |
| Theorem 6 (LP-Duality Spread-Subsampling Lemma) | **Proved (conditional on Spread Lemma)** | Section 6 |
| **Open Problem 1:** $\kappa_{\mathrm{disj}}(w, r) = O(r + \log w)$ vs. $\Omega(r \cdot f(w))$ | **OPEN** (strong evidence for additive; diagonal $r = \ln w$ is core) | Sections 5–6 |
| **Open Problem 2:** $\kappa_{\mathrm{disj}}(w, 2) = \Theta(\frac{\ln w}{\ln \ln w})$ vs. $\Theta(\ln w)$ | **OPEN** (gap of $\ln \ln w$ remains) | Section 2 |

---

## 1. Setup, LP Duality, and Closed-Subset Reduction

Let $\mathcal{F}$ be a finite family of nonempty subsets of a ground set $X$ ($|X| = n$). We say $\mathcal{F}$ is **$w$-uniform** if $|A| = w$ for all $A \in \mathcal{F}$, and **$w$-bounded** if $|A| \le w$ for all $A \in \mathcal{F}$. A probability distribution $\mu$ on $\mathcal{F}$ is **$\kappa$-spread** ($\kappa > 0$) if for every nonempty $S \subseteq X$,
$$\sum_{A \in \mathcal{F},\, S \subseteq A} \mu(A) \;\le\; \kappa^{-|S|}.$$
The **maximum weighted spread** $\kappa^*(\mathcal{F})$ is the supremum of $\kappa$ for which a $\kappa$-spread probability distribution on $\mathcal{F}$ exists; the **unweighted spread** $\kappa_{\mathrm{unif}}(\mathcal{F})$ restricts to the uniform distribution $\mu(A) = 1/|\mathcal{F}|$.

Let $\nu(\mathcal{F})$ denote the matching (packing) number of $\mathcal{F}$ (maximum number of pairwise disjoint sets in $\mathcal{F}$). The **Disjoint-Sets Spread Problem** asks for:
$$\kappa_{\mathrm{disj}}(w, r) \;:=\; \sup \bigl\{\, \kappa^*(\mathcal{F}) \;:\; \mathcal{F} \text{ is } w\text{-uniform and } \nu(\mathcal{F}) \le r - 1 \,\bigr\}.$$

### Exact LP Formulation and Dual Witnesses
For fixed $\kappa \ge 1$, a $\kappa$-spread probability distribution exists on $\mathcal{F}$ if and only if the optimal value $V(\kappa)$ of the linear program
$$V(\kappa) \;=\; \max_{\mu \ge 0} \sum_{A \in \mathcal{F}} \mu(A) \quad \text{s.t.} \quad \sum_{A \in \mathcal{F},\, S \subseteq A} \mu(A) \le \kappa^{-|S|} \;\;\forall \emptyset \neq S \subseteq X$$
satisfies $V(\kappa) \ge 1$. By strong LP duality, $V(\kappa)$ equals the dual minimum:
$$V(\kappa) \;=\; \min_{y \ge 0} \sum_{\emptyset \neq S \subseteq X} y_S \kappa^{-|S|} \quad \text{s.t.} \quad \sum_{\emptyset \neq S \subseteq A} y_S \ge 1 \;\;\forall A \in \mathcal{F}.$$
Hence $1/\kappa^*(\mathcal{F}) = q_f(\mathcal{F})$ is precisely Talagrand's **fractional expectation threshold**. Any dual cover $y \ge 0$ with $\sum_S y_S \kappa^{-|S|} < 1$ is a certificate proving $\kappa^*(\mathcal{F}) < \kappa$ (formalized in `SunflowerSpread.not_isSpreadDist_of_dual_cover`).

**Closed-Subset Reduction (Exact for $\kappa \ge 1$):** For any nonempty $S$ contained in at least one set of $\mathcal{F}$, its closure $\mathrm{cl}(S) := \bigcap \{A \in \mathcal{F} : S \subseteq A\}$ satisfies $S \subseteq \mathrm{cl}(S)$ (so $\kappa^{-|\mathrm{cl}(S)|} \le \kappa^{-|S|}$) and appears in the exact same members of $\mathcal{F}$. Thus the LP only requires constraints over closed nonempty intersections of $\mathcal{F}$. Our Python solver `spread_lp.py` uses this exact reduction with HiGHS + bisection to compute $\kappa^*(\mathcal{F})$, $\mu^*$, and $y^*$ to $10^{-9}$ precision, verifying primal feasibility, dual feasibility, and duality gap $< 10^{-7}$ on every solve.

---

## 2. Theorem 1: The Generalized Additive Lower Bound $\mathcal{G}_{r, h, M}$

### Theorem 1 (Additive Lower Bound for All $r \ge 2$)
Let $r \ge 2$, $h \ge 2$, $b := r + h - 2$, and $M \ge 1$ be integers satisfying $b^h \le M \binom{b}{h}$. Partition $n = M b$ vertices into $M$ disjoint blocks $B_1, \dots, B_M$ of size $b$, and define the $w$-uniform family ($w = M + h - 1$):
$$\mathcal{G}_{r, h, M} \;:=\; \bigl\{\, C_i \cup \{x_j : j \in [M] \setminus \{i\}\} \;:\; i \in [M],\; C_i \in \binom{B_i}{h},\; x_j \in B_j \,\bigr\}.$$
Then:
1. $\nu(\mathcal{G}_{r, h, M}) = r - 1$ (no $r$ pairwise disjoint sets, and $r - 1$ pairwise disjoint sets do exist).
2. The exact maximum weighted spread (primal uniform distribution = level-1 dual cover $y_{\{x\}} = 1/w$) is
$$\kappa^*(\mathcal{G}_{r, h, M}) \;=\; \frac{M b}{M + h - 1} \;=\; \frac{M(r + h - 2)}{M + h - 1}.$$
3. Setting $M = \lceil b^h / \binom{b}{h} \rceil$ gives $w = M + h - 1$ with $\ln w \sim h \ln h$ and
$$\kappa_{\mathrm{disj}}(w, r) \;\ge\; r + (1 - o(1)) \frac{\ln w}{\ln \ln w}.$$
In particular, for $r = 2$ ($b = h = s$, $M = s^s$, $w = s^s + s - 1$, $|\mathcal{G}_{s, s^s}| = s^w$):
$$\kappa^*(\mathcal{G}_{s, s^s}) \;=\; \frac{s^{s+1}}{s^s + s - 1} \;=\; s - O(s^{-(s-2)}) \;=\; (1 - o(1))\frac{\ln w}{\ln \ln w} \;\longrightarrow\; \infty.$$

**Proof Sketch (Machine-Checked in `SunflowerSpread/AdditiveLowerBound.lean`):**
- *No $r$ disjoint sets (`G_family_noDisjoint`):* Take any $r$ pairwise disjoint sets $A_1, \dots, A_r \in \mathcal{G}_{r,h,M}$, and let $B_{i_1}$ be the heavy block of $A_1$. Inside $B_{i_1}$, $A_1$ contributes $h$ elements and each $A_2, \dots, A_r$ contributes at least $1$ element (either $1$ or $h$). By disjointness, $h + (r - 1) \le |B_{i_1}| = r + h - 2$, contradiction.
- *Exact spread (`G_family_uniformSpread`):* Since $h \ge 2$, the heavy block $i$ is uniquely recoverable, so $|\mathcal{G}_{r,h,M}| = M \binom{b}{h} b^{M-1}$. For any nonempty $S$ hitting blocks in sizes $a_1 \ge \dots \ge a_t \ge 1$:
  - If $a_2 \ge 2$, $\Pr[S \subseteq A] = 0$.
  - If $a_1 \ge 2$ and $a_2 = \dots = a_t = 1$ ($|S| = a_1 + t - 1$), if $a_1 > h$ then $\Pr = 0$; otherwise
    $$\Pr[S \subseteq A] = \frac{\binom{b - a_1}{h - a_1}}{M \binom{b}{h}} b^{-(t-1)} \le \frac{b^{h - a_1}}{b^h} b^{-(t-1)} = b^{-|S|} \le \kappa^{-|S|},$$
    using $\binom{b - a_1}{h - a_1} \le b^{h - a_1}$ and $M \binom{b}{h} \ge b^h$.
  - If $a_1 = \dots = a_t = 1$ ($|S| = t$), using $b \binom{b-1}{h-1} = h \binom{b}{h}$ and Bernoulli's inequality:
    $$\Pr[S \subseteq A] = b^{-t}\left(\frac{t h + M - t}{M}\right) = b^{-t}\left(1 + t \frac{h-1}{M}\right) \le b^{-t}\left(1 + \frac{h-1}{M}\right)^t = \left(\frac{M b}{M + h - 1}\right)^{-t} = \kappa^{-|S|}.$$
- *Dual tightness:* Assigning $y_{\{x\}} = 1/w$ to all $n = M b$ vertices covers every $w$-set with cost $n/(w \kappa) = 1$. $\square$

### Embedding Inside Dual-Tribes $[s]^w$ vs. Linear Code Barrier
- **Nonlinear Intersecting Code (`verify_constructions.py`):** Partition $w = M s$ coordinates ($M = s^s$) into $M$ groups $G_1, \dots, G_M$ of size $s$. Let $\mathcal{C}_{s, s^s, s} \subseteq [s]^w$ consist of vectors equal to $0^s$ on one group $G_i$ and containing at least one $0$ in every other group $G_j$ ($j \neq i$). Then $\mathcal{C}_{s, s^s, s}$ is an intersecting subfamily of the complete $w$-partite hypergraph $K_{s,\dots,s}^{(w)}$ with rigorously proved spread $\kappa^* \ge \frac{q s}{1 + q^s} \sim (1 - e^{-1})\frac{\ln w}{\ln \ln w}$ (where $q = 1 - (1 - 1/s)^s$).
- **Linear Code Barrier:** By contrast, every **linear** intersecting code $\mathcal{C} \subseteq \mathbb{F}_q^w$ (no codeword of full weight $w$) has $\kappa^*(\mathcal{C}) \le q^{1/(q-1)} \le 2$. Indeed, $\mathcal{C}$ is $q^\alpha$-spread iff every coordinate subset $I$ satisfies $\mathrm{rank}(G_I) \ge \alpha |I|$, while no full-weight codeword means the columns of $G$ define hyperplanes covering $\mathbb{F}_q^k$; picking a minimal covering $I$ of rank $d$, any $d$ independent hyperplanes miss $(\mathbb{F}_q^\times)^d$, and by Alon–Füredi (1993) covering $(\mathbb{F}_q^\times)^d$ requires $\ge d(q-2)$ additional hyperplanes, forcing $|I| \ge d(q-1)$ and $\alpha \le 1/(q-1)$.
- **Read-Once Alternating OR–AND Barrier:** For $F = f \wedge f^*$ built from any read-once alternating OR–AND tree $f$ of uniformity $\le w$, tracking the exact recurrence $(w, \kappa; w^*, \kappa^*) \mapsto (w, d^{1/w}\kappa; d w^*, \kappa^*)$ under $\mathrm{OR}_d$ and its dual under $\mathrm{AND}_d$ proves $\min(\kappa(f), \kappa(f^*)) = O(\frac{\ln w}{\ln \ln w})$.

---

## 3. Theorem 2: Universal Shifted (Left-Compressed) Upper Bound

### Theorem 2 (Machine-Checked in `SunflowerSpread/ShiftedUpperBound.lean`)
Let $\mathcal{F} \subseteq \binom{\mathbb{N}}{w}$ be a **shifted** (left-compressed) $w$-uniform family with no $r$ pairwise disjoint sets ($r \ge 2$). Then:
1. For every probability distribution $\mu$ on $\mathcal{F}$ and every $\kappa \ge 2 e r$, $\mu$ is **not** $\kappa$-spread (`shifted_noDisjoint_not_spread_2er`). Thus $\kappa^*(\mathcal{F}) < 2 e r = O(r)$ (no $\log w$ dependence!).
2. For $r = 2$ (shifted intersecting families), $\kappa^*(\mathcal{F}) < 5$ (`shifted_intersecting_not_spread_five`), and sharply $\kappa^*(\mathcal{F}) < \frac{9}{2} = 4.5$ (`shifted_intersecting_not_spread_nine_halves`), where $9/2$ is the exact root of $\sum_{k=1}^\infty \binom{2k-1}{k} \kappa^{-k} = \frac{1}{2}((1-4/\kappa)^{-1/2}-1) = 1$.

**Proof Sketch:**
1. *Coordinatewise dominance (`shifted_mem_of_le`):* By strong induction on $\sum_{z \in A} z$, picking the smallest sorted index $k_0$ where $B[k_0] < A[k_0]$ guarantees $B[k_0] \notin A$ and preserves sorted order upon replacing $A[k_0]$ with $B[k_0]$.
2. *Frankl-type shifted witness (`shifted_noDisjoint_witness`):* Every $A \in \mathcal{F}$ must satisfy $|A \cap \{0, \dots, r k - 2\}| \ge k$ for some $1 \le k \le w$; otherwise $A[i] \ge r(i+1) - 1$ for all $0 \le i < w$, allowing greedy extraction of $r - 1$ pairwise disjoint sets $B^{(0)}, \dots, B^{(r-2)}$ in $\mathbb{N} \setminus A$ each coordinatewise $\le A$, giving $r$ pairwise disjoint sets in $\mathcal{F}$.
3. *Explicit dual cover:* Place dual weight $y_S = 1$ on every $S \in \bigcup_{k=1}^w \binom{\{0,\dots,rk-2\}}{k}$. By (2) every $A \in \mathcal{F}$ is covered. Using $\binom{rk-1}{k} \le \frac{(rk)^k}{k!} \le (e r)^k$, at $\kappa \ge 2 e r$ the dual cost is $\le \sum_{k=1}^w 2^{-k} = 1 - 2^{-w} < 1$. For $r = 2$ at $\kappa = 9/2$, letting $S_w = \sum_{k=0}^w \binom{2k}{k}(2/9)^k$ and applying the discrete arcsine convolution $\sum_{k=0}^n \binom{2k}{k}\binom{2(n-k)}{n-k} = 4^n$ (proved via Chu–Vandermonde on falling factorials at $x = y = -1/2$) gives $S_w^2 \le \sum_{n=0}^{2w} (8/9)^n = 9(1 - (8/9)^{2w+1}) < 9$, so $S_w < 3$ and $\sum_{k=1}^w \binom{2k-1}{k}(2/9)^k = \frac{1}{2}(S_w - 1) < 1$. $\square$

*Consequence:* Because $\kappa^*(\mathcal{G}_{s, s^s}) \to \infty$ while every shifted intersecting family has $\kappa^* < 4.5$, left-shifting **cannot** preserve high spread.

---

## 4. Theorem 3: Exact Small-$w$ Optima, Compositions, and Exact LP Tables

### Theorem 3 (Small-$w$ Structure & Exact Values)
1. **Uniform = Bounded & Monotonicity:** For all $w \ge 1, r \ge 2$, $\kappa_{\mathrm{disj}}^{\mathrm{unif}}(w, r) = \kappa_{\mathrm{disj}}^{\mathrm{bounded}}(w, r)$ and $\kappa_{\mathrm{disj}}(w + 1, r) \ge \kappa_{\mathrm{disj}}(w, r)$ (pad sets of size $a < w$ with $w - a$ uniform elements from a disjoint pool of size $N \ge w \kappa$; the $+1$-step is machine-checked in `PaddingAndRP2.lean`).
2. **Exact value $\kappa_{\mathrm{disj}}(3, 2) = 2$:** The 6-vertex, 10-set $\mathbb{R}P^2$ triangulation achieves $\kappa^* = 2$ (machine-checked in `rp2Family_uniformSpread_two`). Conversely, for any hypergraph $\mathcal{H}$, $\kappa^*(\mathcal{H}) \le \tau^*(\mathcal{H})$ (level-1 dual cover). By Füredi (1981), every 3-uniform intersecting hypergraph satisfies $\tau^*(\mathcal{H}) \le 2$ unless it contains the Fano plane $PG(2, 2)$; since no 3-set outside $PG(2, 2)$ hits all 7 Fano lines, $PG(2, 2)$ is maximal intersecting with $\kappa^*(PG(2, 2)) = 7^{1/3} \approx 1.9129 < 2$.
3. **Exact value $\kappa_{\mathrm{disj}}(2, 3) = 2.5$:** $K_5$ achieves $\kappa^* = 2.5$. For graphs with $\nu(G) \le 2$, $\nu^*(G) = \tau^*(G)$ is half-integral and $\le 3$; the unique case with $\nu^*(G) > 2.5$ is $\nu^*(G) = 3$, forcing $G = K_3 \sqcup K_3$ (maximal with $\nu \le 2$), which has $\kappa^*(K_3 \sqcup K_3) = \sqrt{6} \approx 2.4495 < 2.5$.
4. **Small-$w$ Record for $r = 3$:** Composing the 3-wise intersecting family $K(4, 3)^{\circ d}$ ($\kappa \to 2$) with $K(5, 2)$ yields no-3-disjoint $2 \cdot 3^d$-uniform families achieving $\kappa^* = 10/3 = 3.3333$ at $w = 6$, $\kappa^* = 4.0410$ at $w = 18$, and $\kappa^* \to \sqrt{20} \approx 4.4721$ as $d \to \infty$.

### Exact LP & Analytic Spread Summary Table

#### A. Intersecting Families ($r = 2$)
| Family | $w$ | $n$ | $|\mathcal{F}|$ | $\kappa_{\mathrm{unif}}$ | $\kappa^*$ (exact) | Dual Support Anatomy |
|---|---:|---:|---:|---:|---:|---|
| $K(3, 2)$ | 2 | 3 | 3 | 1.50000 | **1.50000** (opt) | $\|S\|=1$: 3 verts |
| $K(5, 3)$ | 3 | 5 | 10 | 1.66667 | 1.66667 | $\|S\|=1$: 5 verts |
| $HM(n, 3)$ | 3 | $n$ | $3n-8$ | $\to 1$ | 1.46557 ($\kappa^{-1}+\kappa^{-3}=1$) | Mixed $\|S\| \in \{1, 3\}$ |
| $PG(2, 2)$ (Fano) | 3 | 7 | 7 | 1.91293 | 1.91293 ($7^{1/3}$) | $\|S\|=3$: 7 lines |
| **$\mathbb{R}P^2$ triangulation** | **3** | **6** | **10** | **2.00000** | **2.00000 (opt)** | $\|S\|=1$: 6 verts |
| $PG(2, 3)$ | 4 | 13 | 13 | 1.89883 | 1.89883 ($13^{1/4}$) | $\|S\|=4$: 13 lines |
| $\mathrm{MAJ}_3^{\circ 2}$ | 4 | 9 | 27 | 2.12132 | 2.12132 ($3/\sqrt{2}$) | $\|S\|=2$: 9 block-pairs |
| **GreedyMax ($n=9$)** | **4** | **9** | **36** | **2.25000** | **2.25000 ($9/4$)** | $\|S\|=1$: 9 verts |
| **GreedyMax ($n=12$)** | **5** | **12** | **90** | 2.15443 | **2.32661** | Mixed $\|S\| \in \{1, 3, 4, 5\}$ |
| $K(3,2) \circ \mathbb{R}P^2$ | 6 | 18 | 300 | 2.46621 | **2.46621 ($15^{1/3}$)** | $\|S\|=3$: 30 triples |
| $(\mathbb{R}P^2)^{\circ 3}$ | 27 | 216 | $10^{13}$ | 3.00533 | **3.00533** ($\to \sqrt{10}$) | Analytic DP |
| $\mathcal{G}_{4, 256}$ | 259 | 1024 | $4^{259}$ | 3.95367 | **3.95367** | $\|S\|=1$: $y_{\{x\}}=1/w$ |
| $\mathcal{G}_{s, s^s}$ | $s^s+s-1$ | $s^{s+1}$ | $s^w$ | $\frac{s^{s+1}}{s^s+s-1}$ | $\mathbf{(1-o(1))\frac{\ln w}{\ln\ln w}}$ | $\|S\|=1$: $y_{\{x\}}=1/w$ |

#### B. No-$r$-Disjoint Families ($r \ge 3$) & Scaling of $\kappa^* / r$
| Family | $r$ | $w$ | $n$ | $\kappa^*$ (exact) | $\kappa^* / r$ | Source / Dual |
|---|---:|---:|---:|---:|---:|---|
| $K(5, 2)$ | 3 | 2 | 5 | **2.50000** (opt) | 0.8333 | $\|S\|=1$ |
| GreedyNo3Disj | 3 | 3 | 9 | **3.00000** | 1.0000 | Mixed $\|S\| \in \{1, 2, 3\}$ |
| GreedyNo3Disj | 3 | 4 | 12 | **3.00000** | 1.0000 | Mixed $\|S\| \in \{1, 2, 3, 4\}$ |
| **$K(4,3) \circ K(5,2)$** | **3** | **6** | **20** | **3.33333** | **1.1111** | Analytic DP |
| **$K(4,3)^{\circ 2} \circ K(5,2)$** | **3** | **18** | **80** | **4.04103** | **1.3470** | Analytic DP ($\to \sqrt{20}$) |
| GreedyNo4Disj | 4 | 3 | 12 | 3.78210 | 0.9455 | Mixed $\|S\| \in \{1, 2, 3\}$ |
| $K(14, 3)$ / Greedy | 5 | 3 | 14 | 4.66667 | 0.9333 | $\|S\|=1$ |
| $\mathcal{G}_{10, 10, M}$ | 10 | $8.16 \times 10^7$ | — | **18.0000** | 1.8000 | Exact ($\approx r + \frac{\ln w}{\ln\ln w}$) |
| $\mathcal{G}_{50, 10, M}$ | 50 | $8.26 \times 10^6$ | — | **58.0000** | 1.1600 | Exact ($\approx r + \frac{\ln w}{\ln\ln w}$) |
| $\mathcal{G}_{200, 10, M}$ | 200 | $4.52 \times 10^6$ | — | **208.000** | 1.0400 | Exact ($\approx r + \frac{\ln w}{\ln\ln w}$) |

Across all tested small-$w$ greedy searches and all optimized $(b, h, \ell)$ partial-block parameters up to $r = 50, w = 10^8$, $\kappa^*/r$ approaches $1 + \frac{\ln w}{r \ln \ln w}$ (purely additive) rather than growing multiplicatively with $w$.

---

## 5. Theorem 4: $r$-Wise Intersecting Spread Dichotomy

Composing an **$r$-wise intersecting** family $\mathcal{B}_r$ ($\bigcap_{i=1}^r A_i \neq \emptyset$ for all $A_i \in \mathcal{B}_r$) with $K(2r-1, 2)$ yields a no-$r$-disjoint family with spread $\ge \min\bigl((r - \frac{1}{2})\kappa_1,\, \sqrt{\binom{2r-1}{2}\kappa_1}\bigr) \approx r\sqrt{2 \kappa_1}$. To test whether this breaks $O(r + \ln w)$, we prove a sharp dichotomy for the maximum spread $\kappa_{r\text{-wise}}(w)$ of an $r$-wise intersecting $w$-uniform family:

### Theorem 4
1. **Universal Upper Bound (Machine-Checked in `SunflowerSpread/RWiseIntersecting.lean`):** For every $r \ge 2$ and every $r$-wise intersecting $w$-uniform $\kappa$-spread family $\mathcal{B}$,
   $$\kappa^{r - 1} \;\le\; w \qquad \text{i.e.,} \qquad \kappa^*(\mathcal{B}) \;\le\; w^{\frac{1}{r - 1}}.$$
   *Proof:* Let $A_1, \dots, A_r \sim \mu^r$ be i.i.d. Since $\bigcap_{i=1}^r A_i \neq \emptyset$ always,
   $$1 \;\le\; \mathbb{E}\Bigl[\bigl|\bigcap_{i=1}^r A_i\bigr|\Bigr] = \sum_{x \in X} \Pr[x \in A]^r \;\le\; \kappa^{-(r-1)} \sum_{x \in X} \Pr[x \in A] = w \kappa^{-(r-1)}. \quad \square$$
   In particular, for **all $r \ge \ln w$**, $\kappa^*(\mathcal{B}) \le e + o(1) = O(1)$, so $\mathcal{B}_r \circ K(2r-1, 2)$ can never beat $O(r)$ when $r \ge \ln w$.
2. **Diverging Lower Bound for Fixed $r$ (LP-Verified in `verify_rwise_and_subsampling.py`):** Given any $\kappa_0$-spread family $\mathcal{I}$ on $[M]$ with no $3$ pairwise disjoint sets, define the block-lift $\mathcal{B}(\mathcal{I}, s)$ on $M$ blocks $B_1, \dots, B_M$ of size $s$ by taking full blocks $B_i$ for $i \in I \in \mathcal{I}$ and 1 uniform element from each $B_j$ ($j \notin I$). Then $\mathcal{B}(\mathcal{I}, s)$ is **3-wise intersecting** (any 3 sets have some two sharing a full block $B_i$, which the third hits!), and by the binomial theorem for any $S$ hitting $p$ blocks in $\ge 2$ elements and $q$ blocks in $1$ element:
   $$\Pr[S \subseteq A] \;\le\; \kappa_0^{-p} \left(\frac{1}{\kappa_0} + \frac{1}{s}\right)^q \implies \kappa^*(\mathcal{B}(\mathcal{I}, s)) \;\ge\; \min\left(\kappa_0^{1/s},\; \frac{1}{\kappa_0^{-1} + s^{-1}}\right).$$
   Taking $\mathcal{I} = \mathcal{G}_{3, h', M'}$ with $\kappa_0 = s^s$ gives $\kappa_{3\text{-wise}}(w) \ge (1 - o(1))\frac{\ln\ln w}{\ln\ln\ln w} \to \infty$; iterating $(r-1)$ times shows $\kappa_{r\text{-wise}}(w) \to \infty$ for every fixed $r \ge 2$.

---

## 6. Proof Barriers, Subsampling Factorization, and the Diagonal Open Problem

### Theorem 5 (Single-Set Hitting-Probability Meta-Barrier)
Let $C \ge 1$ be any fixed constant, let $w$ be large, set $r = \ln w$, and set $\kappa = C(r + \ln w) = 2 C r$. Compare two $w$-uniform families:
- **Family A:** $K(rw - 1, w)$, which has $\nu(A) = r - 1$ (NO $r$ disjoint sets), $\kappa^*(A) = r - 1/w$, and threshold $p_c(A) = 1/r$.
- **Family B:** Dual-Tribes $K_{\kappa, \dots, \kappa}^{(w)}$, which has $\nu(B) = 2 C r \gg r$, $\kappa^*(B) = C(r + \ln w)$, and threshold $p_c(B) = \frac{\ln w}{\kappa} = \frac{1}{2 C} \gg \frac{1}{r}$.

For **every** $p \in \left(\frac{1}{r}, 1\right)$ (as $w \to \infty$), $\Pr_{W \sim \mathrm{Bin}(n, p)}[\exists S \in A,\, S \subseteq W] > \Pr_{W \sim \mathrm{Bin}(n, p)}[\exists S \in B,\, S \subseteq W]$ (for $p \in (\frac{1}{r}, \frac{1}{2C})$, A is hit with probability $1 - e^{-\Omega(w)}$ while B is hit with probability $o(1)$; even at $p = \frac{1}{2}$, A's miss probability $e^{-\Omega(rw)}$ is exponentially smaller than B's $\approx w 2^{-\kappa}$).

**Consequence:** *No proof method that passes from $\kappa$-spreadness to $r$ disjoint sets solely via the single-set hitting curve $p \mapsto \Pr_{W \sim \mathrm{Bin}(n, p)}[\exists S \in \mathcal{F},\, S \subseteq W]$ (this includes ALWZ, Rao, Tao, BCW's $2r$-coloring, Stoeckl, FKNP, and Park–Pham applied to $\mathcal{F}$) can ever prove $\kappa_{\mathrm{disj}}(w, r) = O(r + \log w)$ or even $o(r \log w)$ at $r = \ln w$.*

### Theorem 6 (LP-Duality Spread-Subsampling Lemma)
Let $C_{\mathrm{SL}}$ be the Spread Lemma constant (so $\kappa q \ge C_{\mathrm{SL}} \ln w \implies \Pr_{W \sim \mathrm{Bin}(n, q)}[W \text{ hits } \mathcal{F}] \ge \frac{3}{4}$). If $\mathcal{F}$ is $w$-uniform $\kappa$-spread and $V \sim \mathrm{Bin}(n, p)$ satisfies $\kappa p \ge 2 C_{\mathrm{SL}} \kappa' \ln w$, then $\Pr_V[\kappa^*(\mathcal{F}[V]) \ge \kappa'] \ge \frac{1}{2}$.

*Proof:* Suppose for contradiction that $\Pr_V[\kappa^*(\mathcal{F}[V]) < \kappa'] > \frac{1}{2}$. For every $V$ in this event, LP duality provides a dual cover $y^{(V)} \ge 0$ of $\mathcal{F}[V]$ with $\sum_S y^{(V)}_S (\kappa')^{-|S|} < 1$. Sampling $W \sim \mathrm{Bin}(V, \frac{1}{2\kappa'})$ conditionally gives $\Pr[W \text{ hits } \mathcal{F} \mid V] \le \sum_S y^{(V)}_S (2\kappa')^{-|S|} < \frac{1}{2}$ on all such $V$, hence unconditionally $\Pr[W \text{ hits } \mathcal{F}] < \frac{1}{2}\cdot\frac{1}{2} + \frac{1}{2}\cdot 1 = \frac{3}{4}$. Yet marginally $W \sim \mathrm{Bin}(n, \frac{p}{2\kappa'})$ has $\kappa \cdot \frac{p}{2\kappa'} \ge C_{\mathrm{SL}} \ln w$, contradicting the Spread Lemma. $\square$

### Complete Diagnostic of Seven Tested Proof Routes for $O(r + \log w)$

| Proof Route | Exact Verified Obstruction |
|---|---|
| 1. Single-set hitting probability $\Pr[W \text{ hits } \mathcal{F}]$ | **Theorem 5:** $K(rw-1, w)$ strictly dominates $C(r+\ln w)$-spread Dual-Tribes across $p \in (1/r, 1)$ at $r = \ln w$. |
| 2. Worst-case peeling $\kappa^*(\mathcal{F} - B_1) \ge \kappa^*(\mathcal{F}) - O(1)$ | **Refuted by $\mathcal{G}_{r, h, M}$:** deleting any $B_1$ drops $\kappa^*$ by $h \approx \frac{\ln w}{\ln \ln w}$ in one shot (steps $2, \dots, r-1$ then drop by $1$ each; verified in `verify_additive_bounds.py`). |
| 3. Averaged deletion induction ($B_1 \sim \mu$) | Only yields $\Pr[A \cap B_1 = \emptyset] \le \kappa_{r-1}/\kappa$, already satisfied by Dual-Tribes ($\approx e^{-w/\kappa}$). |
| 4. Trace onto maximal packing $M$ ($\{A \cap M\}$) | Preserves $\kappa$-spread and shrinks uniformity to $\frac{2rw}{\kappa}$, but destroys $\nu \le r - 1$ (intersections can occur outside $M$). |
| 5. Tao/Rao entropy with maximal packing $M(U)$ | Gives $\mathbb{E}[|T|\log\kappa] - H(T \mid U) \le w \log 2$ for $T = A \cap M(U)$; fails because $\mathbb{E}[|T|] \le \frac{(r-1)w}{\kappa}$ puts $\frac{\kappa |T|}{e r w} < 1$. |
| 6. Rödl nibble / Pippenger–Spencer / 2nd moment | Codegree ratio $\Delta_2 / \Delta_1 \le 1/\kappa$ is insufficient; nibble correlation is $w \Delta_2 / \Delta_1 = w/\kappa \gg 1$ ($\mathcal{G}_{s,s^s}$ has $\Delta_2/\Delta_1 \to 0$ yet $\nu = 1$). |
| 7. Pairwise-overlap repair / Talagrand on $\nu(\mathcal{F}[W])$ | Clean parts $D_j$ are disjoint ($0.99w$), but repairing $C_j$ via $(1/r)$-slices still loses $\ln(w/100) \approx \ln w$; Talagrand's $w$-certifiability loses a factor of $w$ in $\exp(-r/(4w))$. |

### The Sharp Frontier: Two Open Problems
1. **Diagonal Spread-Packing Problem ($r = \ln w$):** Does every $(C \ln w)$-spread $w$-uniform family contain $\ln w$ pairwise disjoint sets ($\kappa_{\mathrm{disj}}(w, \ln w) = O(\ln w)$ vs. BCW's $O((\ln w)^2)$)? Combined with a $\ln w$-free **Strong Spread-Subsampling Theorem** ($\kappa p \ge C \ln w \implies \kappa^*(\mathcal{F}[V]) \ge c \kappa p$ w.h.p.), this single diagonal case implies $\kappa_{\mathrm{disj}}(w, r) = O(r + \ln w)$ for all $r$ and resolves the Erdős–Rado Sunflower Conjecture for all $r \ge \ln w$.
2. **Exact Intersecting Asymptotics ($r = 2$):** Close the $\ln \ln w$ gap between $(1 - o(1))\frac{\ln w}{\ln \ln w} \le \kappa_{\mathrm{disj}}(w, 2) \le O(\ln w)$.

---

## 7. Artifact & Lean 4 Verification Index

All files are in this repository:

- **Lean 4.36.0 + Mathlib v4.36.0 Library (`lean/`):**
  - `lean/SunflowerSpread/Basic.lean` — Core definitions (`IsUniform`, `HasDisjoint`, `NoDisjoint`, `IsIntersecting`, `IsRWiseIntersecting`, `IsSpreadDist`, `IsUniformSpread`) and `not_isSpreadDist_of_dual_cover`.
  - `lean/SunflowerSpread/AdditiveLowerBound.lean` — Theorem 1 (`G_family`, `G_family_uniform`, `G_family_noDisjoint`, `G_family_uniformSpread`, `G_intersecting_spread`, `exists_intersecting_spread_gt`).
  - `lean/SunflowerSpread/ShiftedUpperBound.lean` — Theorem 2 (`IsShifted`, `shifted_mem_of_le`, `shifted_noDisjoint_witness`, `shifted_noDisjoint_not_spread_2er`, `shifted_intersecting_not_spread_five`, `shifted_intersecting_not_spread_nine_halves`).
  - `lean/SunflowerSpread/RWiseIntersecting.lean` — Theorem 4a (`rWiseIntersecting_spread_pow_le`).
  - `lean/SunflowerSpread/PaddingAndRP2.lean` — Theorem 3a (`rp2Family_uniform`, `rp2Family_intersecting`, `rp2Family_uniformSpread_two`, `padding_step_preserves_spread_and_noDisjoint`).
  - *Build & Axiom Verification:* `lake build` succeeds cleanly (3202 jobs, `warningAsError = true`, `autoImplicit = false`, zero `sorry`s, zero `axiom`/`native_decide`/`unsafe`). Every listed theorem depends strictly on `[propext, Classical.choice, Quot.sound]`.
- **LaTeX Manuscript:** `paper.tex` (self-contained LaTeX version of this research note).
- **Python LP & Verification Suite:**
  - `spread_lp.py` — Exact bisection + HiGHS LP + closed-subset reduction + dual witness verifier.
  - `explore_families.py`, `run_benchmarks.py`, `search_extremal.py`, `explore_deep.py` — Benchmark & extremal search suites ($r = 2, 3$).
  - `attack_r_dependence.py`, `verify_constructions.py`, `verify_additive_bounds.py`, `inspect_duals_and_subsampling.py`, `verify_rwise_and_subsampling.py` — Exact verifications for Theorems 1–5 and empirical diagnostics.
