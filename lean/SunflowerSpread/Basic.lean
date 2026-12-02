module

public import Mathlib.Data.Finset.Powerset
public import Mathlib.Data.Finset.Sort
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Data.Fintype.Prod
public import Mathlib.Data.Nat.Choose.Sum
public import Mathlib.Data.Nat.Choose.Bounds
public import Mathlib.Basic.Real.Basic
public import Mathlib.Analysis.Complex.Exponential
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.FinCases

@[expose] public section

open scoped BigOperators

namespace SunflowerSpread

variable {α : Type*} [DecidableEq α]

/-- A finite set family `F` is `w`-uniform if every set in `F` has cardinality `w`. -/
def IsUniform (F : Finset (Finset α)) (w : ℕ) : Prop :=
  ∀ A ∈ F, A.card = w

/-- A finite set family `F` is `w`-bounded if every set in `F` has cardinality at most `w`. -/
def IsBounded (F : Finset (Finset α)) (w : ℕ) : Prop :=
  ∀ A ∈ F, A.card ≤ w

/-- `F` contains `r` pairwise disjoint sets. -/
def HasDisjoint (F : Finset (Finset α)) (r : ℕ) : Prop :=
  ∃ f : Fin r → Finset α, (∀ i, f i ∈ F) ∧ Pairwise (fun i j => Disjoint (f i) (f j))

/-- `F` has no `r` pairwise disjoint sets. -/
def NoDisjoint (F : Finset (Finset α)) (r : ℕ) : Prop :=
  ¬ HasDisjoint F r

/-- `F` is intersecting if every two sets in `F` have nonempty intersection. -/
def IsIntersecting (F : Finset (Finset α)) : Prop :=
  ∀ A ∈ F, ∀ B ∈ F, (A ∩ B).Nonempty

/-- `F` is `r`-wise intersecting if every `r` sets in `F` share a common element. -/
def IsRWiseIntersecting (F : Finset (Finset α)) (r : ℕ) : Prop :=
  ∀ f : Fin r → Finset α, (∀ i, f i ∈ F) → ∃ x : α, ∀ i, x ∈ f i

lemma isIntersecting_iff_noDisjoint_two (F : Finset (Finset α)) :
    IsIntersecting F ↔ NoDisjoint F 2 := by
  constructor
  · intro h ⟨f, hf, hdisj⟩
    have h01 : Disjoint (f 0) (f 1) := hdisj (by decide)
    obtain ⟨x, hx⟩ := h (f 0) (hf 0) (f 1) (hf 1)
    exact Finset.disjoint_left.mp h01 (Finset.mem_inter.mp hx).1 (Finset.mem_inter.mp hx).2
  · intro h A hA B hB
    by_contra hne
    rw [Finset.not_nonempty_iff_eq_empty] at hne
    have hdisj : Disjoint A B := Finset.disjoint_iff_inter_eq_empty.mpr hne
    apply h
    refine ⟨fun i => if i = 0 then A else B, ?_, ?_⟩
    · intro i
      fin_cases i <;> simp [hA, hB]
    · intro i j hij
      fin_cases i <;> fin_cases j
      · exact (hij rfl).elim
      · simpa using hdisj
      · simpa using hdisj.symm
      · exact (hij rfl).elim

lemma isIntersecting_iff_isRWiseIntersecting_two (F : Finset (Finset α)) :
    IsIntersecting F ↔ IsRWiseIntersecting F 2 := by
  constructor
  · intro h f hf
    obtain ⟨x, hx⟩ := h (f 0) (hf 0) (f 1) (hf 1)
    refine ⟨x, ?_⟩
    intro i
    fin_cases i
    · exact (Finset.mem_inter.mp hx).1
    · exact (Finset.mem_inter.mp hx).2
  · intro h A hA B hB
    obtain ⟨x, hx⟩ := h (fun i => if i = 0 then A else B) (by
      intro i; fin_cases i <;> simp [hA, hB])
    refine ⟨x, Finset.mem_inter.mpr ⟨?_, ?_⟩⟩
    · simpa using hx 0
    · simpa using hx 1

/-- A probability distribution `μ` on `F` is `κ`-spread if `κ > 0`, `μ` is nonnegative and sums
to `1` on `F`, and for every nonempty subset `S`, `∑_{A ∈ F, S ⊆ A} μ(A) ≤ κ⁻¹ ^ |S|`. -/
structure IsSpreadDist (F : Finset (Finset α)) (μ : Finset α → ℝ) (κ : ℝ) : Prop where
  kappa_pos : 0 < κ
  nonneg : ∀ A ∈ F, 0 ≤ μ A
  sum_eq_one : ∑ A ∈ F, μ A = 1
  spread : ∀ S : Finset α, S.Nonempty →
    ∑ A ∈ F.filter (fun A => S ⊆ A), μ A ≤ κ⁻¹ ^ S.card

/-- `F` is uniformly `κ`-spread if the uniform distribution on `F` is `κ`-spread. -/
def IsUniformSpread (F : Finset (Finset α)) (κ : ℝ) : Prop :=
  F.Nonempty ∧ 0 < κ ∧
    ∀ S : Finset α, S.Nonempty →
      ((F.filter (fun A => S ⊆ A)).card : ℝ) ≤ κ⁻¹ ^ S.card * (F.card : ℝ)

lemma IsUniformSpread.to_isSpreadDist {F : Finset (Finset α)} {κ : ℝ}
    (h : IsUniformSpread F κ) :
    IsSpreadDist F (fun _ => (F.card : ℝ)⁻¹) κ := by
  rcases h with ⟨hne, hκ, hsp⟩
  have hcard_pos : (0 : ℝ) < (F.card : ℝ) := Nat.cast_pos.mpr hne.card_pos
  refine ⟨hκ, ?_, ?_, ?_⟩
  · intro _ _
    exact inv_nonneg.mpr hcard_pos.le
  · simp [Finset.sum_const, nsmul_eq_mul, mul_inv_cancel₀ hcard_pos.ne']
  · intro S hS
    simp only [Finset.sum_const, nsmul_eq_mul]
    rw [← div_eq_mul_inv, div_le_iff₀ hcard_pos]
    exact hsp S hS

/-- **LP Dual Witness Lemma:** If a nonnegative dual cover `y` on nonempty sets `C` satisfies
`∑_{S ∈ C, S ⊆ A} y S ≥ 1` for every `A ∈ F` and `∑_{S ∈ C} y S * κ⁻¹ ^ |S| < 1`, then
no probability distribution `μ` on `F` can be `κ`-spread. -/
theorem not_isSpreadDist_of_dual_cover
    {F C : Finset (Finset α)} {μ y : Finset α → ℝ} {κ : ℝ}
    (hC_ne : ∀ S ∈ C, S.Nonempty)
    (hy_nn : ∀ S ∈ C, 0 ≤ y S)
    (hcover : ∀ A ∈ F, (1 : ℝ) ≤ ∑ S ∈ C.filter (fun S => S ⊆ A), y S)
    (hcost : ∑ S ∈ C, y S * κ⁻¹ ^ S.card < 1) :
    ¬ IsSpreadDist F μ κ := by
  intro hsp
  have h1 : (1 : ℝ) ≤ ∑ A ∈ F, μ A * ∑ S ∈ C.filter (fun S => S ⊆ A), y S := by
    calc (1 : ℝ) = ∑ A ∈ F, μ A := hsp.sum_eq_one.symm
      _ = ∑ A ∈ F, μ A * 1 := by simp
      _ ≤ ∑ A ∈ F, μ A * ∑ S ∈ C.filter (fun S => S ⊆ A), y S := by
        refine Finset.sum_le_sum fun A hA => ?_
        exact mul_le_mul_of_nonneg_left (hcover A hA) (hsp.nonneg A hA)
  have hswap :
      ∑ A ∈ F, μ A * ∑ S ∈ C.filter (fun S => S ⊆ A), y S =
      ∑ S ∈ C, y S * ∑ A ∈ F.filter (fun A => S ⊆ A), μ A := by
    simp only [Finset.mul_sum, Finset.sum_filter]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun S _ => ?_
    refine Finset.sum_congr rfl fun A _ => ?_
    by_cases hSA : S ⊆ A <;> simp [hSA, mul_comm]
  have h2 : ∑ S ∈ C, y S * ∑ A ∈ F.filter (fun A => S ⊆ A), μ A ≤
      ∑ S ∈ C, y S * κ⁻¹ ^ S.card := by
    refine Finset.sum_le_sum fun S hS => ?_
    exact mul_le_mul_of_nonneg_left (hsp.spread S (hC_ne S hS)) (hy_nn S hS)
  linarith

/-- Helper: partition cardinality by a decidable predicate. -/
lemma card_filter_add_card_filter_not {β : Type*} [DecidableEq β]
    (s : Finset β) (p : β → Prop) [DecidablePred p] :
    (s.filter p).card + (s.filter (fun x => ¬ p x)).card = s.card := by
  have hdisj : Disjoint (s.filter p) (s.filter (fun x => ¬ p x)) := by
    rw [Finset.disjoint_left]
    intro x h1 h2
    exact (Finset.mem_filter.mp h2).2 (Finset.mem_filter.mp h1).2
  rw [← Finset.card_union_of_disjoint hdisj]
  congr 1
  ext x
  simp only [Finset.mem_union, Finset.mem_filter]
  tauto

/-- Helper: Bernoulli's inequality `1 + n * x ≤ (1 + x) ^ n` for `0 ≤ x`. -/
lemma bernoulli_ineq {x : ℝ} (hx : 0 ≤ x) : ∀ n : ℕ, 1 + (n : ℝ) * x ≤ (1 + x) ^ n := by
  intro n
  induction n with
  | zero => simp
  | succ m ih =>
    rw [pow_succ, Nat.cast_succ]
    have h1 : (1 + (m : ℝ) * x) * (1 + x) ≤ (1 + x) ^ m * (1 + x) :=
      mul_le_mul_of_nonneg_right ih (by linarith)
    nlinarith [mul_nonneg (Nat.cast_nonneg m) (mul_nonneg hx hx)]

/-- Helper: subadditivity of nonnegative sums over a `biUnion`. -/
lemma sum_biUnion_le_sum {ι β : Type*} [DecidableEq β]
    (s : Finset ι) (t : ι → Finset β) (f : β → ℝ) (hf : ∀ b, 0 ≤ f b) :
    ∑ b ∈ s.biUnion t, f b ≤ ∑ i ∈ s, ∑ b ∈ t i, f b := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.biUnion_insert, Finset.sum_insert ha]
    have hunion : ∑ b ∈ t a ∪ s.biUnion t, f b ≤ ∑ b ∈ t a, f b + ∑ b ∈ s.biUnion t, f b := by
      have h := Finset.sum_union_inter (s₁ := t a) (s₂ := s.biUnion t) (f := f)
      have hinter_nn : 0 ≤ ∑ b ∈ t a ∩ s.biUnion t, f b :=
        Finset.sum_nonneg fun b _ => hf b
      linarith
    linarith

end SunflowerSpread
