module

public import SunflowerSpread.Basic

@[expose] public section

open scoped BigOperators

namespace SunflowerSpread

/-- Parameterization of sets in `G_family M b h`: a heavy block `i : Fin M`,
an `h`-element subset `C` of `Fin b`, and one element `x j : Fin b` in every other block `j ≠ i`. -/
abbrev GCode (M b h : ℕ) :=
  Σ (i : Fin M), {C : Finset (Fin b) // C.card = h} × ({j : Fin M // j ≠ i} → Fin b)

/-- The set `C_i ∪ {(j, x j) : j ≠ i}` corresponding to a code `c : GCode M b h`. -/
def evalG {M b h : ℕ} (c : GCode M b h) : Finset (Fin M × Fin b) :=
  c.2.1.1.image (fun y => (c.1, y)) ∪
    Finset.univ.image (fun j : {j : Fin M // j ≠ c.1} => (j.1, c.2.2 j))

/-- The generalized additive family `G_{r, h, M}` (with `b = r + h - 2`). -/
def G_family (M b h : ℕ) : Finset (Finset (Fin M × Fin b)) :=
  Finset.univ.image (evalG (M := M) (b := b) (h := h))

lemma mem_evalG_iff {M b h : ℕ} (c : GCode M b h) (p : Fin M × Fin b) :
    p ∈ evalG c ↔
      (p.1 = c.1 ∧ p.2 ∈ c.2.1.1) ∨ (∃ hne : p.1 ≠ c.1, p.2 = c.2.2 ⟨p.1, hne⟩) := by
  simp only [evalG, Finset.mem_union, Finset.mem_image, Finset.mem_univ, true_and]
  constructor
  · rintro (⟨y, hy, rfl⟩ | ⟨⟨j, hj⟩, rfl⟩)
    · exact Or.inl ⟨rfl, hy⟩
    · exact Or.inr ⟨hj, rfl⟩
  · rintro (⟨h1, h2⟩ | ⟨hne, h2⟩)
    · left
      exact ⟨p.2, h2, Prod.ext h1.symm rfl⟩
    · right
      exact ⟨⟨p.1, hne⟩, Prod.ext rfl h2.symm⟩

lemma filter_evalG_eq {M b h : ℕ} (c : GCode M b h) :
    (evalG c).filter (fun p => p.1 = c.1) = c.2.1.1.image (fun y => (c.1, y)) := by
  ext p
  simp only [Finset.mem_filter, mem_evalG_iff, Finset.mem_image]
  constructor
  · rintro ⟨(⟨h1, h2⟩ | ⟨hne, _⟩), hp⟩
    · exact ⟨p.2, h2, Prod.ext h1.symm rfl⟩
    · exact (hne hp).elim
  · rintro ⟨y, hy, rfl⟩
    exact ⟨Or.inl ⟨rfl, hy⟩, rfl⟩

lemma filter_evalG_ne {M b h : ℕ} (c : GCode M b h) {j : Fin M} (hj : j ≠ c.1) :
    (evalG c).filter (fun p => p.1 = j) = {(j, c.2.2 ⟨j, hj⟩)} := by
  ext p
  simp only [Finset.mem_filter, mem_evalG_iff, Finset.mem_singleton]
  constructor
  · rintro ⟨(⟨h1, _⟩ | ⟨hne, h2⟩), hp⟩
    · exact (hj (hp.symm.trans h1)).elim
    · have hj_eq : (⟨p.1, hne⟩ : {k : Fin M // k ≠ c.1}) = ⟨j, hj⟩ := Subtype.ext hp
      exact Prod.ext hp (by rw [h2, hj_eq])
  · rintro rfl
    exact ⟨Or.inr ⟨hj, rfl⟩, rfl⟩

lemma card_filter_evalG_eq {M b h : ℕ} (c : GCode M b h) :
    ((evalG c).filter (fun p => p.1 = c.1)).card = h := by
  rw [filter_evalG_eq, Finset.card_image_of_injective _ (fun _ _ h => (Prod.mk.inj h).2)]
  exact c.2.1.2

lemma card_filter_evalG_ne {M b h : ℕ} (c : GCode M b h) {j : Fin M} (hj : j ≠ c.1) :
    ((evalG c).filter (fun p => p.1 = j)).card = 1 := by
  rw [filter_evalG_ne c hj, Finset.card_singleton]

lemma card_subtype_ne_fin {M : ℕ} (i : Fin M) :
    Fintype.card {j : Fin M // j ≠ i} = M - 1 := by
  rw [← Finset.card_univ]
  have hbij : (Finset.univ : Finset {j : Fin M // j ≠ i}).card = (Finset.univ.erase i).card := by
    refine Finset.card_bij (fun j _ => j.1) ?_ ?_ ?_
    · intro j _; exact Finset.mem_erase.mpr ⟨j.2, Finset.mem_univ _⟩
    · intro _ _ _ _ h; exact Subtype.ext h
    · intro j hj
      exact ⟨⟨j, (Finset.mem_erase.mp hj).1⟩, Finset.mem_univ _, rfl⟩
  rw [hbij, Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_univ, Fintype.card_fin]

lemma evalG_card {M b h : ℕ} (c : GCode M b h) :
    (evalG c).card = h + M - 1 := by
  have hdisj : Disjoint (c.2.1.1.image (fun y => (c.1, y)))
      (Finset.univ.image (fun j : {j : Fin M // j ≠ c.1} => (j.1, c.2.2 j))) := by
    rw [Finset.disjoint_left]
    intro p hp1 hp2
    rcases Finset.mem_image.mp hp1 with ⟨y, _, rfl⟩
    rcases Finset.mem_image.mp hp2 with ⟨⟨j, hj⟩, _, hEq⟩
    exact hj (Prod.mk.inj hEq).1
  rw [evalG, Finset.card_union_of_disjoint hdisj]
  rw [Finset.card_image_of_injective _ (fun _ _ h => (Prod.mk.inj h).2)]
  rw [Finset.card_image_of_injective _ (fun a b h => Subtype.ext (Prod.mk.inj h).1)]
  rw [c.2.1.2, Finset.card_univ, card_subtype_ne_fin c.1]
  have hM : 1 ≤ M := Nat.succ_le_of_lt c.1.pos
  omega

lemma G_family_uniform (M b h : ℕ) :
    IsUniform (G_family M b h) (h + M - 1) := by
  intro A hA
  rcases Finset.mem_image.mp hA with ⟨c, _, rfl⟩
  exact evalG_card c

lemma evalG_injective {M b h : ℕ} (hh : 2 ≤ h) :
    Function.Injective (evalG (M := M) (b := b) (h := h)) := by
  rintro ⟨i₁, C₁, x₁⟩ ⟨i₂, C₂, x₂⟩ hEq
  have hi : i₁ = i₂ := by
    by_contra hne
    have h1 := card_filter_evalG_eq (⟨i₁, C₁, x₁⟩ : GCode M b h)
    have h2 := card_filter_evalG_ne (⟨i₂, C₂, x₂⟩ : GCode M b h) hne
    change ((evalG ⟨i₁, C₁, x₁⟩).filter (fun p => p.1 = i₁)).card = h at h1
    change ((evalG ⟨i₂, C₂, x₂⟩).filter (fun p => p.1 = i₁)).card = 1 at h2
    rw [hEq] at h1
    omega
  subst hi
  have hC : C₁ = C₂ := by
    apply Subtype.ext
    have hf1 := filter_evalG_eq (⟨i₁, C₁, x₁⟩ : GCode M b h)
    have hf2 := filter_evalG_eq (⟨i₁, C₂, x₂⟩ : GCode M b h)
    change (evalG ⟨i₁, C₁, x₁⟩).filter (fun p => p.1 = i₁) = C₁.1.image (fun y => (i₁, y)) at hf1
    change (evalG ⟨i₁, C₂, x₂⟩).filter (fun p => p.1 = i₁) = C₂.1.image (fun y => (i₁, y)) at hf2
    rw [hEq] at hf1
    have hImg : C₁.1.image (fun y => (i₁, y)) = C₂.1.image (fun y => (i₁, y)) := hf1.symm.trans hf2
    ext y
    constructor
    · intro hy
      have : (i₁, y) ∈ C₂.1.image (fun y => (i₁, y)) := hImg ▸ Finset.mem_image_of_mem _ hy
      rcases Finset.mem_image.mp this with ⟨y', hy', hmk⟩
      exact (Prod.mk.inj hmk).2 ▸ hy'
    · intro hy
      have : (i₁, y) ∈ C₁.1.image (fun y => (i₁, y)) := hImg.symm ▸ Finset.mem_image_of_mem _ hy
      rcases Finset.mem_image.mp this with ⟨y', hy', hmk⟩
      exact (Prod.mk.inj hmk).2 ▸ hy'
  have hx : x₁ = x₂ := by
    funext j
    have hf1 := filter_evalG_ne (⟨i₁, C₁, x₁⟩ : GCode M b h) j.2
    have hf2 := filter_evalG_ne (⟨i₁, C₂, x₂⟩ : GCode M b h) j.2
    change (evalG ⟨i₁, C₁, x₁⟩).filter (fun p => p.1 = j.1) = {(j.1, x₁ j)} at hf1
    change (evalG ⟨i₁, C₂, x₂⟩).filter (fun p => p.1 = j.1) = {(j.1, x₂ j)} at hf2
    rw [hEq] at hf1
    have hS : ({(j.1, x₁ j)} : Finset (Fin M × Fin b)) = {(j.1, x₂ j)} := hf1.symm.trans hf2
    exact (Prod.mk.inj (Finset.singleton_injective hS)).2
  subst hC
  subst hx
  rfl

/-- **Theorem 1 (Part A — No `r` pairwise disjoint sets):**
When `b = r + h - 2` (with `2 ≤ r`, `1 ≤ h`), `G_family M b h` has NO `r` pairwise disjoint sets. -/
theorem G_family_noDisjoint {M r h : ℕ} (hr : 2 ≤ r) (hh : 1 ≤ h) :
    NoDisjoint (G_family M (r + h - 2) h) r := by
  intro ⟨f, hf, hdisj⟩
  let b := r + h - 2
  have h0_mem : f ⟨0, by omega⟩ ∈ G_family M b h := hf ⟨0, by omega⟩
  rcases Finset.mem_image.mp h0_mem with ⟨c₀, _, hc₀⟩
  let i₀ : Fin M := c₀.1
  let fiber : Fin r → Finset (Fin M × Fin b) := fun k => (f k).filter (fun p => p.1 = i₀)
  have hfiber_disj : Set.PairwiseDisjoint (Finset.univ : Finset (Fin r)) fiber := by
    intro k₁ _ k₂ _ hk
    exact (hdisj hk).mono (Finset.filter_subset _ _) (Finset.filter_subset _ _)
  have hfiber_sub : (Finset.univ.biUnion fiber) ⊆
      (Finset.univ : Finset (Fin b)).image (fun y => (i₀, y)) := by
    intro p hp
    rcases Finset.mem_biUnion.mp hp with ⟨k, _, hpk⟩
    have hp1 : p.1 = i₀ := (Finset.mem_filter.mp hpk).2
    exact Finset.mem_image.mpr ⟨p.2, Finset.mem_univ _, Prod.ext hp1.symm rfl⟩
  have hsum_le : ∑ k : Fin r, (fiber k).card ≤ b := by
    calc ∑ k : Fin r, (fiber k).card
        = (Finset.univ.biUnion fiber).card := (Finset.card_biUnion hfiber_disj).symm
      _ ≤ ((Finset.univ : Finset (Fin b)).image (fun y => (i₀, y))).card :=
          Finset.card_le_card hfiber_sub
      _ = b := by
          rw [Finset.card_image_of_injective _ (fun _ _ h => (Prod.mk.inj h).2),
              Finset.card_univ, Fintype.card_fin]
  have hcard0 : (fiber ⟨0, by omega⟩).card = h := by
    change ((f ⟨0, by omega⟩).filter (fun p => p.1 = i₀)).card = h
    rw [← hc₀]
    exact card_filter_evalG_eq c₀
  have hcard_ge1 : ∀ k : Fin r, 1 ≤ (fiber k).card := by
    intro k
    rcases Finset.mem_image.mp (hf k) with ⟨ck, _, hck⟩
    change 1 ≤ ((f k).filter (fun p => p.1 = i₀)).card
    rw [← hck]
    by_cases heq : i₀ = ck.1
    · rw [heq, card_filter_evalG_eq ck]
      exact hh
    · rw [card_filter_evalG_ne ck heq]
  have hsum_ge : h + (r - 1) ≤ ∑ k : Fin r, (fiber k).card := by
    let k0 : Fin r := ⟨0, by omega⟩
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ k0), hcard0]
    have hrest : r - 1 ≤ ∑ k ∈ Finset.univ.erase k0, (fiber k).card := by
      calc r - 1
          = ∑ _k ∈ Finset.univ.erase k0, 1 := by
            simp [Finset.card_erase_of_mem, Fintype.card_fin]
        _ ≤ ∑ k ∈ Finset.univ.erase k0, (fiber k).card :=
            Finset.sum_le_sum fun k _ => hcard_ge1 k
    omega
  omega

/-- Fiber of `S` at block `j : Fin M`, projected onto `Fin b`. -/
def blockFiber {M b : ℕ} (S : Finset (Fin M × Fin b)) (j : Fin M) : Finset (Fin b) :=
  (S.filter (fun p => p.1 = j)).image Prod.snd

lemma card_blockFiber {M b : ℕ} (S : Finset (Fin M × Fin b)) (j : Fin M) :
    (blockFiber S j).card = (S.filter (fun p => p.1 = j)).card := by
  apply Finset.card_image_of_injOn
  intro p hp q hq hpq
  have hp1 : p.1 = j := (Finset.mem_filter.mp hp).2
  have hq1 : q.1 = j := (Finset.mem_filter.mp hq).2
  exact Prod.ext (hp1.trans hq1.symm) hpq

lemma sum_card_blockFiber {M b : ℕ} (S : Finset (Fin M × Fin b)) :
    ∑ j : Fin M, (blockFiber S j).card = S.card := by
  simp_rw [card_blockFiber]
  rw [← Finset.card_biUnion]
  · congr 1
    ext p
    simp
  · intro j₁ _ j₂ _ hj
    change Disjoint _ _
    rw [Finset.disjoint_left]
    intro p hp1 hp2
    exact hj ((Finset.mem_filter.mp hp1).2.symm.trans (Finset.mem_filter.mp hp2).2)

lemma subset_evalG_iff {M b h : ℕ} (S : Finset (Fin M × Fin b)) (c : GCode M b h) :
    S ⊆ evalG c ↔
      blockFiber S c.1 ⊆ c.2.1.1 ∧
      ∀ j : {j : Fin M // j ≠ c.1}, blockFiber S j.1 ⊆ {c.2.2 j} := by
  constructor
  · intro hS
    refine ⟨?_, ?_⟩
    · intro y hy
      rcases Finset.mem_image.mp hy with ⟨p, hp, rfl⟩
      rcases Finset.mem_filter.mp hp with ⟨hpS, hp1⟩
      rcases (mem_evalG_iff c p).mp (hS hpS) with ⟨_, hyC⟩ | ⟨hne, _⟩
      · exact hyC
      · exact (hne hp1).elim
    · intro j y hy
      rcases Finset.mem_image.mp hy with ⟨p, hp, rfl⟩
      rcases Finset.mem_filter.mp hp with ⟨hpS, hp1⟩
      rcases (mem_evalG_iff c p).mp (hS hpS) with ⟨h1, _⟩ | ⟨hne, h2⟩
      · exact (j.2 (hp1.symm.trans h1)).elim
      · simp only [Finset.mem_singleton]
        have hj_eq : (⟨p.1, hne⟩ : {k : Fin M // k ≠ c.1}) = j := Subtype.ext hp1
        rw [← hj_eq]
        exact h2
  · rintro ⟨hC, hx⟩ p hpS
    rw [mem_evalG_iff]
    by_cases h1 : p.1 = c.1
    · left
      refine ⟨h1, hC ?_⟩
      exact Finset.mem_image.mpr ⟨p, Finset.mem_filter.mpr ⟨hpS, h1⟩, rfl⟩
    · right
      refine ⟨h1, ?_⟩
      have hy : p.2 ∈ blockFiber S p.1 :=
        Finset.mem_image.mpr ⟨p, Finset.mem_filter.mpr ⟨hpS, rfl⟩, rfl⟩
      exact Finset.mem_singleton.mp (hx ⟨p.1, h1⟩ hy)

/-- Cardinality of `{C : Finset (Fin b) // C.card = h ∧ T ⊆ C}` equals `(b - T.card).choose (h - T.card)`
when `T.card ≤ h`, and `0` otherwise. -/
lemma card_subsets_containing {b h : ℕ} (T : Finset (Fin b)) :
    (Finset.univ.filter (fun C : {C : Finset (Fin b) // C.card = h} => T ⊆ C.1)).card =
      if T.card ≤ h then (b - T.card).choose (h - T.card) else 0 := by
  by_cases hle : T.card ≤ h
  · simp only [hle, ↓reduceIte]
    let comp : Finset (Fin b) := Finset.univ \ T
    have hcomp_card : comp.card = b - T.card := by
      rw [Finset.card_sdiff_of_subset (Finset.subset_univ T), Finset.card_univ, Fintype.card_fin]
    rw [← hcomp_card, ← Finset.card_powersetCard (h - T.card) comp]
    refine Finset.card_bij (fun C _ => C.1 \ T) ?_ ?_ ?_
    · intro C hC
      have hTC : T ⊆ C.1 := (Finset.mem_filter.mp hC).2
      rw [Finset.mem_powersetCard]
      refine ⟨?_, ?_⟩
      · intro x hx
        rcases Finset.mem_sdiff.mp hx with ⟨_, hxT⟩
        exact Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hxT⟩
      · rw [Finset.card_sdiff_of_subset hTC, C.2]
    · intro C₁ hC₁ C₂ hC₂ hEq
      have h1 : T ⊆ C₁.1 := (Finset.mem_filter.mp hC₁).2
      have h2 : T ⊆ C₂.1 := (Finset.mem_filter.mp hC₂).2
      apply Subtype.ext
      rw [← Finset.union_sdiff_of_subset h1, ← Finset.union_sdiff_of_subset h2, hEq]
    · intro D hD
      rw [Finset.mem_powersetCard] at hD
      have hdisj : Disjoint T D := by
        rw [Finset.disjoint_left]
        intro x hxT hxD
        exact (Finset.mem_sdiff.mp (hD.1 hxD)).2 hxT
      have hcard : (T ∪ D).card = h := by
        rw [Finset.card_union_of_disjoint hdisj, hD.2]
        omega
      refine ⟨⟨T ∪ D, hcard⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.subset_union_left⟩, ?_⟩
      exact Finset.union_sdiff_cancel_left hdisj
  · simp only [hle, ↓reduceIte]
    rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro C _ hTC
    have := Finset.card_le_card hTC
    rw [C.2] at this
    omega

/-- Counting assignments `x : {j // j ≠ i} → Fin b` covering `blockFiber S j` for all `j ≠ i`. -/
lemma card_assignments_covering {M b : ℕ} (S : Finset (Fin M × Fin b)) (i : Fin M) :
    (Finset.univ.filter (fun x : {j : Fin M // j ≠ i} → Fin b =>
      ∀ j, blockFiber S j.1 ⊆ {x j})).card =
      if ∀ j : {j : Fin M // j ≠ i}, (blockFiber S j.1).card ≤ 1 then
        b ^ ((Finset.univ.filter (fun j : {j : Fin M // j ≠ i} => blockFiber S j.1 = ∅)).card)
      else 0 := by
  let avail : {j : Fin M // j ≠ i} → Finset (Fin b) :=
    fun j => Finset.univ.filter (fun y : Fin b => blockFiber S j.1 ⊆ {y})
  have hfilt :
      Finset.univ.filter (fun x : {j : Fin M // j ≠ i} → Fin b =>
        ∀ j, blockFiber S j.1 ⊆ {x j}) = Fintype.piFinset avail := by
    ext x
    simp [avail]
  rw [hfilt, Fintype.card_piFinset]
  by_cases hall : ∀ j : {j : Fin M // j ≠ i}, (blockFiber S j.1).card ≤ 1
  · simp only [eq_true hall, ↓reduceIte]
    have hcard_j : ∀ j : {j : Fin M // j ≠ i},
        (avail j).card = if blockFiber S j.1 = ∅ then b else 1 := by
      intro j
      by_cases hemp : blockFiber S j.1 = ∅
      · simp only [hemp, ↓reduceIte]
        have : avail j = Finset.univ := by ext y; simp [avail, hemp]
        rw [this, Finset.card_univ, Fintype.card_fin]
      · simp only [hemp, ↓reduceIte]
        have hpos : 0 < (blockFiber S j.1).card :=
          Finset.card_pos.mpr (Finset.nonempty_iff_ne_empty.mpr hemp)
        have h1 : (blockFiber S j.1).card = 1 := le_antisymm (hall j) hpos
        rcases Finset.card_eq_one.mp h1 with ⟨y₀, hy₀⟩
        have : avail j = {y₀} := by
          ext y
          simp [avail, hy₀, eq_comm]
        rw [this, Finset.card_singleton]
    simp_rw [hcard_j]
    rw [Finset.prod_ite, Finset.prod_const, Finset.prod_const_one, mul_one]
  · simp only [hall, ↓reduceIte]
    push Not at hall
    rcases hall with ⟨j₀, hj₀⟩
    refine Finset.prod_eq_zero (Finset.mem_univ j₀) ?_
    rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro y _ hsub
    have := Finset.card_le_card hsub
    rw [Finset.card_singleton] at this
    omega

/-- Total cardinality of `G_family M b h` when `2 ≤ h`. -/
lemma G_family_card {M b h : ℕ} (hh : 2 ≤ h) :
    (G_family M b h).card = M * b.choose h * b ^ (M - 1) := by
  rw [G_family, Finset.card_image_of_injective _ (evalG_injective hh)]
  rw [Finset.card_univ, Fintype.card_sigma]
  have hC_card : Fintype.card {C : Finset (Fin b) // C.card = h} = b.choose h := by
    have hC := card_subsets_containing (b := b) (h := h) (∅ : Finset (Fin b))
    simp only [Finset.card_empty, Nat.zero_le, ↓reduceIte, Nat.sub_zero, Finset.empty_subset,
      Finset.filter_true, Finset.card_univ] at hC
    exact hC
  have hfiber : ∀ i : Fin M,
      Fintype.card ({C : Finset (Fin b) // C.card = h} × ({j : Fin M // j ≠ i} → Fin b)) =
        b.choose h * b ^ (M - 1) := by
    intro i
    rw [Fintype.card_prod, hC_card, Fintype.card_fun, Fintype.card_fin, card_subtype_ne_fin i]
  simp_rw [hfiber]
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul, mul_assoc]

/-- Helper binomial inequality: `(b - a).choose (h - a) ≤ b ^ (h - a)`. -/
lemma choose_sub_le_pow (b h a : ℕ) : (b - a).choose (h - a) ≤ b ^ (h - a) := by
  calc (b - a).choose (h - a)
      ≤ (b - a) ^ (h - a) := Nat.choose_le_pow (b - a) (h - a)
    _ ≤ b ^ (h - a) := Nat.pow_le_pow_left (Nat.sub_le b a) (h - a)

/-- Helper identity: `b * (b - 1).choose (h - 1) = h * b.choose h` for `1 ≤ h` and `1 ≤ b`. -/
lemma mul_choose_pred {b h : ℕ} (hh : 1 ≤ h) (hb : 1 ≤ b) :
    b * (b - 1).choose (h - 1) = h * b.choose h := by
  obtain ⟨b', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : b ≠ 0)
  obtain ⟨h', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : h ≠ 0)
  simp only [Nat.succ_sub_succ_eq_sub, Nat.sub_zero]
  have h1 : (b' + 1) * b'.choose h' = (b' + 1).choose (h' + 1) * (h' + 1) :=
    Nat.add_one_mul_choose_eq b' h'
  linarith

/-- **Theorem 1 (Part B — Exact Uniform Spread of `G_family M b h`):**
If `2 ≤ h ≤ b`, `1 ≤ M`, and `b ^ h ≤ M * b.choose h`, then `G_family M b h` is uniformly
`κ`-spread with `κ = (M * b : ℝ) / (M + h - 1 : ℝ)`. -/
theorem G_family_uniformSpread
    {M b h : ℕ} (hM : 1 ≤ M) (hh : 2 ≤ h) (hhb : h ≤ b)
    (hMb : b ^ h ≤ M * b.choose h) :
    IsUniformSpread (G_family M b h) ((M * b : ℝ) / ((M + h - 1 : ℕ) : ℝ)) := by
  have hb_pos : 0 < b := by omega
  have hb_pos_R : (0 : ℝ) < (b : ℝ) := Nat.cast_pos.mpr hb_pos
  have hM_pos_R : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr (by omega)
  have hw_pos : 0 < M + h - 1 := by omega
  have hw_pos_R : (0 : ℝ) < ((M + h - 1 : ℕ) : ℝ) := Nat.cast_pos.mpr hw_pos
  have hκ_pos : (0 : ℝ) < (M * b : ℝ) / ((M + h - 1 : ℕ) : ℝ) := by positivity
  have hchoose_pos : 0 < b.choose h := Nat.choose_pos hhb
  have hF_card : (G_family M b h).card = M * b.choose h * b ^ (M - 1) := G_family_card hh
  have hF_ne : (G_family M b h).Nonempty := by
    rw [← Finset.card_pos, hF_card]
    positivity
  refine ⟨hF_ne, hκ_pos, ?_⟩
  intro S hS_ne
  -- Express filter card via sum over i : Fin M
  have hfilt_eq :
      ((G_family M b h).filter (fun A => S ⊆ A)).card =
        ∑ i : Fin M,
          (if (blockFiber S i).card ≤ h then (b - (blockFiber S i).card).choose (h - (blockFiber S i).card) else 0) *
          (if ∀ j : {j : Fin M // j ≠ i}, (blockFiber S j.1).card ≤ 1 then
            b ^ ((Finset.univ.filter (fun j : {j : Fin M // j ≠ i} => blockFiber S j.1 = ∅)).card)
          else 0) := by
    have hbij :
        ((G_family M b h).filter (fun A => S ⊆ A)).card =
          (Finset.univ.filter (fun c : GCode M b h => S ⊆ evalG c)).card := by
      rw [G_family, Finset.filter_image, Finset.card_image_of_injective _ (evalG_injective hh)]
    rw [hbij]
    have hpart :
        (Finset.univ.filter (fun c : GCode M b h => S ⊆ evalG c)).card =
          ∑ i : Fin M,
            ((Finset.univ.filter (fun C : {C : Finset (Fin b) // C.card = h} => blockFiber S i ⊆ C.1)) ×ˢ
             (Finset.univ.filter (fun x : {j : Fin M // j ≠ i} → Fin b =>
               ∀ j, blockFiber S j.1 ⊆ {x j}))).card := by
      rw [← Finset.card_sigma]
      refine Finset.card_bij (fun c _ => ⟨c.1, (c.2.1, c.2.2)⟩) ?_ ?_ ?_
      · intro c hc
        have hSc : S ⊆ evalG c := (Finset.mem_filter.mp hc).2
        rcases (subset_evalG_iff S c).mp hSc with ⟨h1, h2⟩
        simp only [Finset.mem_sigma, Finset.mem_univ, Finset.mem_product, Finset.mem_filter,
          true_and]
        exact ⟨h1, h2⟩
      · rintro ⟨i₁, C₁, x₁⟩ _ ⟨i₂, C₂, x₂⟩ _ hEq
        cases hEq
        rfl
      · rintro ⟨i, C, x⟩ hmem
        simp only [Finset.mem_sigma, Finset.mem_univ, Finset.mem_product, Finset.mem_filter,
          true_and] at hmem
        exact ⟨⟨i, C, x⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, (subset_evalG_iff S ⟨i, C, x⟩).mpr hmem⟩, rfl⟩
    rw [hpart]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.card_product, card_subsets_containing, card_assignments_covering]

  have hκ_le_b : (M * b : ℝ) / ((M + h - 1 : ℕ) : ℝ) ≤ (b : ℝ) := by
    rw [div_le_iff₀ hw_pos_R]
    have hle : (M : ℝ) ≤ ((M + h - 1 : ℕ) : ℝ) := by
      exact_mod_cast (by omega : M ≤ M + h - 1)
    nlinarith
  have hinv_b_le : (b : ℝ)⁻¹ ≤ ((M * b : ℝ) / ((M + h - 1 : ℕ) : ℝ))⁻¹ :=
    inv_anti₀ hκ_pos hκ_le_b

  by_cases hge2 : ∃ i₀ : Fin M, 2 ≤ (blockFiber S i₀).card
  · rcases hge2 with ⟨i₀, hi₀⟩
    have hother_zero : ∀ i : Fin M, i ≠ i₀ →
        (if (blockFiber S i).card ≤ h then (b - (blockFiber S i).card).choose (h - (blockFiber S i).card) else 0) *
        (if ∀ j : {j : Fin M // j ≠ i}, (blockFiber S j.1).card ≤ 1 then
          b ^ ((Finset.univ.filter (fun j : {j : Fin M // j ≠ i} => blockFiber S j.1 = ∅)).card)
        else 0) = 0 := by
      intro i hi
      have hnot : ¬ ∀ j : {j : Fin M // j ≠ i}, (blockFiber S j.1).card ≤ 1 := by
        intro hall
        have : (blockFiber S i₀).card ≤ 1 := hall ⟨i₀, hi.symm⟩
        omega
      simp only [hnot, ↓reduceIte, mul_zero]
    rw [hfilt_eq, Finset.sum_eq_single i₀ (fun i _ hi => hother_zero i hi) (by simp)]
    by_cases hvalid : (blockFiber S i₀).card ≤ h ∧ ∀ j : {j : Fin M // j ≠ i₀}, (blockFiber S j.1).card ≤ 1
    · rcases hvalid with ⟨ha_le, hrest_le1⟩
      simp only [ha_le, eq_true hrest_le1, ↓reduceIte]
      let a := (blockFiber S i₀).card
      let emptySet := Finset.univ.filter (fun j : {j : Fin M // j ≠ i₀} => blockFiber S j.1 = ∅)
      let hitSet := Finset.univ.filter (fun j : {j : Fin M // j ≠ i₀} => blockFiber S j.1 ≠ ∅)
      have hcard_S : S.card = a + hitSet.card := by
        rw [← sum_card_blockFiber S, ← Finset.add_sum_erase _ _ (Finset.mem_univ i₀)]
        congr 1
        have hbij_hit : ∑ j ∈ Finset.univ.erase i₀, (blockFiber S j).card =
            ∑ j : {j : Fin M // j ≠ i₀}, (blockFiber S j.1).card := by
          refine Finset.sum_bij (fun j hj => ⟨j, (Finset.mem_erase.mp hj).1⟩) ?_ ?_ ?_ ?_
          · intro _ _; exact Finset.mem_univ _
          · intro _ _ _ _ h; exact congrArg Subtype.val h
          · intro j _; exact ⟨j.1, Finset.mem_erase.mpr ⟨j.2, Finset.mem_univ _⟩, rfl⟩
          · intro _ _; rfl
        rw [hbij_hit]
        have hval : ∀ j : {j : Fin M // j ≠ i₀},
            (blockFiber S j.1).card = if blockFiber S j.1 ≠ ∅ then 1 else 0 := by
          intro j
          by_cases hemp : blockFiber S j.1 = ∅
          · simp [hemp]
          · have hpos : 1 ≤ (blockFiber S j.1).card :=
              Finset.card_pos.mpr (Finset.nonempty_iff_ne_empty.mpr hemp)
            have h1 : (blockFiber S j.1).card = 1 := le_antisymm (hrest_le1 j) hpos
            simp [hemp, h1]
        simp_rw [hval, Finset.sum_boole, Nat.cast_id]
        rfl
      have hpart_other : emptySet.card + hitSet.card = M - 1 := by
        have h := card_filter_add_card_filter_not
          (Finset.univ : Finset {j : Fin M // j ≠ i₀})
          (fun j => blockFiber S j.1 = ∅)
        rw [Finset.card_univ, card_subtype_ne_fin i₀] at h
        exact h
      have hnat : (b - a).choose (h - a) * b ^ emptySet.card * b ^ S.card ≤
          M * b.choose h * b ^ (M - 1) := by
        calc (b - a).choose (h - a) * b ^ emptySet.card * b ^ S.card
            = ((b - a).choose (h - a) * b ^ a) * (b ^ emptySet.card * b ^ hitSet.card) := by
              rw [hcard_S, pow_add]; ring
          _ = ((b - a).choose (h - a) * b ^ a) * b ^ (M - 1) := by
              rw [← pow_add, hpart_other]
          _ ≤ b ^ h * b ^ (M - 1) := by
              refine Nat.mul_le_mul_right _ ?_
              calc (b - a).choose (h - a) * b ^ a
                  ≤ b ^ (h - a) * b ^ a := Nat.mul_le_mul_right _ (choose_sub_le_pow b h a)
                _ = b ^ h := by rw [← pow_add, Nat.sub_add_cancel ha_le]
          _ ≤ (M * b.choose h) * b ^ (M - 1) := Nat.mul_le_mul_right _ hMb
      have hreal : (((b - a).choose (h - a) * b ^ emptySet.card : ℕ) : ℝ) ≤
          (b : ℝ)⁻¹ ^ S.card * ((G_family M b h).card : ℝ) := by
        rw [hF_card]
        have hcast : (((b - a).choose (h - a) * b ^ emptySet.card : ℕ) : ℝ) * (b : ℝ) ^ S.card ≤
            ((M * b.choose h * b ^ (M - 1) : ℕ) : ℝ) := by
          exact_mod_cast hnat
        rw [inv_pow, inv_mul_eq_div, le_div_iff₀ (pow_pos hb_pos_R S.card)]
        exact hcast
      calc (((b - a).choose (h - a) * b ^ emptySet.card : ℕ) : ℝ)
          ≤ (b : ℝ)⁻¹ ^ S.card * ((G_family M b h).card : ℝ) := hreal
        _ ≤ ((M * b : ℝ) / ((M + h - 1 : ℕ) : ℝ))⁻¹ ^ S.card * ((G_family M b h).card : ℝ) := by
            refine mul_le_mul_of_nonneg_right ?_ (Nat.cast_nonneg _)
            exact pow_le_pow_left₀ (inv_nonneg.mpr hb_pos_R.le) hinv_b_le S.card
    · have hzero :
          (if (blockFiber S i₀).card ≤ h then (b - (blockFiber S i₀).card).choose (h - (blockFiber S i₀).card) else 0) *
          (if ∀ j : {j : Fin M // j ≠ i₀}, (blockFiber S j.1).card ≤ 1 then
            b ^ ((Finset.univ.filter (fun j : {j : Fin M // j ≠ i₀} => blockFiber S j.1 = ∅)).card)
          else 0) = 0 := by
        by_cases h1 : (blockFiber S i₀).card ≤ h
        · have h2 : ¬ ∀ j : {j : Fin M // j ≠ i₀}, (blockFiber S j.1).card ≤ 1 :=
            fun h2 => hvalid ⟨h1, h2⟩
          simp only [h2, ↓reduceIte, mul_zero]
        · simp only [h1, ↓reduceIte, zero_mul]
      rw [hzero, Nat.cast_zero]
      positivity
  · push Not at hge2
    have hle1 : ∀ j : Fin M, (blockFiber S j).card ≤ 1 := fun j => Nat.lt_succ_iff.mp (hge2 j)
    let hitAll : Finset (Fin M) := Finset.univ.filter (fun j : Fin M => blockFiber S j ≠ ∅)
    let t := hitAll.card
    have ht_eq : S.card = t := by
      rw [← sum_card_blockFiber S]
      have hval : ∀ j : Fin M, (blockFiber S j).card = if blockFiber S j ≠ ∅ then 1 else 0 := by
        intro j
        by_cases hemp : blockFiber S j = ∅
        · simp [hemp]
        · have hpos : 1 ≤ (blockFiber S j).card :=
            Finset.card_pos.mpr (Finset.nonempty_iff_ne_empty.mpr hemp)
          have h1 : (blockFiber S j).card = 1 := le_antisymm (hle1 j) hpos
          simp [hemp, h1]
      simp_rw [hval, Finset.sum_boole, Nat.cast_id]
      rfl
    have ht_le_M : t ≤ M := by
      calc t = hitAll.card := rfl
        _ ≤ (Finset.univ : Finset (Fin M)).card := Finset.card_le_univ _
        _ = M := Fintype.card_fin M
    have hterm : ∀ i : Fin M,
        (if (blockFiber S i).card ≤ h then (b - (blockFiber S i).card).choose (h - (blockFiber S i).card) else 0) *
        (if ∀ j : {j : Fin M // j ≠ i}, (blockFiber S j.1).card ≤ 1 then
          b ^ ((Finset.univ.filter (fun j : {j : Fin M // j ≠ i} => blockFiber S j.1 = ∅)).card)
        else 0) =
        if i ∈ hitAll then (b - 1).choose (h - 1) * b ^ (M - t)
        else b.choose h * b ^ (M - 1 - t) := by
      intro i
      have hi_le_h : (blockFiber S i).card ≤ h := (hle1 i).trans (by omega)
      have hall_j : ∀ j : {j : Fin M // j ≠ i}, (blockFiber S j.1).card ≤ 1 := fun j => hle1 j.1
      simp only [hi_le_h, eq_true hall_j, ↓reduceIte]
      let emptyAll : Finset (Fin M) := Finset.univ.filter (fun j : Fin M => blockFiber S j = ∅)
      have hemptyAll_card : emptyAll.card = M - t := by
        have h := card_filter_add_card_filter_not
          (Finset.univ : Finset (Fin M)) (fun j => blockFiber S j = ∅)
        rw [Finset.card_univ, Fintype.card_fin] at h
        change emptyAll.card + t = M at h
        omega
      have hempty_sub :
          (Finset.univ.filter (fun j : {j : Fin M // j ≠ i} => blockFiber S j.1 = ∅)).card =
            (emptyAll.erase i).card := by
        refine Finset.card_bij (fun j _ => j.1) ?_ ?_ ?_
        · intro j hj
          exact Finset.mem_erase.mpr ⟨j.2, Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hj).2⟩⟩
        · intro _ _ _ _ h; exact Subtype.ext h
        · intro j hj
          rcases Finset.mem_erase.mp hj with ⟨hne, hjE⟩
          exact ⟨⟨j, hne⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hjE).2⟩, rfl⟩
      rw [hempty_sub]
      by_cases hi : i ∈ hitAll
      · simp only [hi, ↓reduceIte]
        have hi_ne : blockFiber S i ≠ ∅ := (Finset.mem_filter.mp hi).2
        have hi_card1 : (blockFiber S i).card = 1 :=
          le_antisymm (hle1 i) (Finset.card_pos.mpr (Finset.nonempty_iff_ne_empty.mpr hi_ne))
        have hi_not_empty : i ∉ emptyAll := by
          simp [emptyAll, hi_ne]
        rw [hi_card1, Finset.erase_eq_of_notMem hi_not_empty, hemptyAll_card]
      · simp only [hi, ↓reduceIte]
        have hi_emp : blockFiber S i = ∅ := by
          simpa [hitAll] using hi
        have hi_card0 : (blockFiber S i).card = 0 := by simp [hi_emp]
        have hi_in_empty : i ∈ emptyAll := by simp [emptyAll, hi_emp]
        rw [hi_card0, Nat.sub_zero, Nat.sub_zero, Finset.card_erase_of_mem hi_in_empty, hemptyAll_card]
        congr 2
        omega
    rw [hfilt_eq, Finset.sum_congr rfl (fun i _ => hterm i)]
    rw [Finset.sum_ite, Finset.sum_const, Finset.sum_const, smul_eq_mul, smul_eq_mul]
    have hhit_card : (Finset.univ.filter (fun i : Fin M => i ∈ hitAll)).card = t := by
      simp [t]
    have hnot_hit_card : (Finset.univ.filter (fun i : Fin M => i ∉ hitAll)).card = M - t := by
      have h := card_filter_add_card_filter_not (Finset.univ : Finset (Fin M)) (fun i => i ∈ hitAll)
      rw [hhit_card, Finset.card_univ, Fintype.card_fin] at h
      omega
    rw [hhit_card, hnot_hit_card]
    have hlhs_mul :
        ((t * ((b - 1).choose (h - 1) * b ^ (M - t)) + (M - t) * (b.choose h * b ^ (M - 1 - t)) : ℕ) : ℝ) *
          (b : ℝ) ^ t =
        ((t * h + (M - t) : ℕ) : ℝ) * (b.choose h : ℝ) * (b : ℝ) ^ (M - 1) := by
      have hnat_id :
          (t * ((b - 1).choose (h - 1) * b ^ (M - t)) + (M - t) * (b.choose h * b ^ (M - 1 - t))) * b ^ t =
          (t * h + (M - t)) * b.choose h * b ^ (M - 1) := by
        have h1 : t * ((b - 1).choose (h - 1) * b ^ (M - t)) * b ^ t =
            t * h * b.choose h * b ^ (M - 1) := by
          have hpow : b ^ (M - t) * b ^ t = b * b ^ (M - 1) := by
            rw [← pow_add, Nat.sub_add_cancel ht_le_M, ← pow_succ', Nat.sub_add_cancel hM]
          calc t * ((b - 1).choose (h - 1) * b ^ (M - t)) * b ^ t
              = t * ((b - 1).choose (h - 1) * (b ^ (M - t) * b ^ t)) := by ring
            _ = t * ((b - 1).choose (h - 1) * (b * b ^ (M - 1))) := by rw [hpow]
            _ = t * ((b * (b - 1).choose (h - 1)) * b ^ (M - 1)) := by ring
            _ = t * ((h * b.choose h) * b ^ (M - 1)) := by rw [mul_choose_pred (by omega) hb_pos]
            _ = t * h * b.choose h * b ^ (M - 1) := by ring
        have h2 : (M - t) * (b.choose h * b ^ (M - 1 - t)) * b ^ t =
            (M - t) * b.choose h * b ^ (M - 1) := by
          by_cases htM : t = M
          · simp [htM]
          · have hlt : t ≤ M - 1 := by omega
            calc (M - t) * (b.choose h * b ^ (M - 1 - t)) * b ^ t
                = (M - t) * b.choose h * (b ^ (M - 1 - t) * b ^ t) := by ring
              _ = (M - t) * b.choose h * b ^ (M - 1) := by
                  rw [← pow_add, Nat.sub_add_cancel hlt]
        rw [add_mul, h1, h2]
        ring
      exact_mod_cast hnat_id
    have hbern :
        ((t * h + (M - t) : ℕ) : ℝ) / (M : ℝ) ≤
          (((M + h - 1 : ℕ) : ℝ) / (M : ℝ)) ^ t := by
      have hcast1 : ((t * h + (M - t) : ℕ) : ℝ) / (M : ℝ) =
          1 + (t : ℝ) * (((h - 1 : ℕ) : ℝ) / (M : ℝ)) := by
        have hnat_eq : t * h + (M - t) = M + t * (h - 1) := by
          have : t * h = t * (h - 1) + t := by
            calc t * h = t * ((h - 1) + 1) := by rw [Nat.sub_add_cancel (by omega)]
              _ = t * (h - 1) + t := by ring
          omega
        rw [hnat_eq]
        push_cast
        field_simp [hM_pos_R.ne']
      have hcast2 : (((M + h - 1 : ℕ) : ℝ) / (M : ℝ)) =
          1 + ((h - 1 : ℕ) : ℝ) / (M : ℝ) := by
        have hnat_eq : M + h - 1 = M + (h - 1) := by omega
        rw [hnat_eq]
        push_cast
        field_simp [hM_pos_R.ne']
      rw [hcast1, hcast2]
      exact bernoulli_ineq (by positivity) t
    rw [ht_eq, hF_card]
    have hinv_eq : (((M * b : ℝ) / ((M + h - 1 : ℕ) : ℝ))⁻¹) ^ t =
        ((((M + h - 1 : ℕ) : ℝ) / (M : ℝ)) ^ t) / (b : ℝ) ^ t := by
      rw [inv_div, ← div_pow]
      have : ((M + h - 1 : ℕ) : ℝ) / (M * b : ℝ) = (((M + h - 1 : ℕ) : ℝ) / (M : ℝ)) / (b : ℝ) := by
        field_simp [hM_pos_R.ne', hb_pos_R.ne']
      rw [this, div_pow]
    rw [hinv_eq]
    have hbt_pos : (0 : ℝ) < (b : ℝ) ^ t := pow_pos hb_pos_R t
    rw [div_mul_eq_mul_div, le_div_iff₀ hbt_pos, hlhs_mul]
    have hF_cast : ((M * b.choose h * b ^ (M - 1) : ℕ) : ℝ) =
        (M : ℝ) * (b.choose h : ℝ) * (b : ℝ) ^ (M - 1) := by push_cast; ring
    rw [hF_cast]
    have hM_mul : ((t * h + (M - t) : ℕ) : ℝ) ≤ ((((M + h - 1 : ℕ) : ℝ) / (M : ℝ)) ^ t) * (M : ℝ) := by
      rwa [div_le_iff₀ hM_pos_R] at hbern
    have hfac_nn : 0 ≤ (b.choose h : ℝ) * (b : ℝ) ^ (M - 1) := by positivity
    calc ((t * h + (M - t) : ℕ) : ℝ) * (b.choose h : ℝ) * (b : ℝ) ^ (M - 1)
        = ((t * h + (M - t) : ℕ) : ℝ) * ((b.choose h : ℝ) * (b : ℝ) ^ (M - 1)) := by ring
      _ ≤ ((((M + h - 1 : ℕ) : ℝ) / (M : ℝ)) ^ t * (M : ℝ)) *
            ((b.choose h : ℝ) * (b : ℝ) ^ (M - 1)) :=
          mul_le_mul_of_nonneg_right hM_mul hfac_nn
      _ = (((M + h - 1 : ℕ) : ℝ) / (M : ℝ)) ^ t *
            ((M : ℝ) * (b.choose h : ℝ) * (b : ℝ) ^ (M - 1)) := by ring

/-- **Theorem 1 (Specialization to `r = 2`, Intersecting Family `G_{s, s^s}`):**
For every integer `s ≥ 2`, `G_family (s ^ s) s s` is `(s^s + s - 1)`-uniform, strictly intersecting,
and uniformly `κ`-spread with `κ = s^(s+1) / (s^s + s - 1)`. -/
theorem G_intersecting_spread {s : ℕ} (hs : 2 ≤ s) :
    IsUniform (G_family (s ^ s) s s) (s + s ^ s - 1) ∧
    IsIntersecting (G_family (s ^ s) s s) ∧
    IsUniformSpread (G_family (s ^ s) s s) (((s ^ s : ℕ) * s : ℝ) / ((s ^ s + s - 1 : ℕ) : ℝ)) := by
  have hM : 1 ≤ s ^ s := Nat.one_le_pow s s (by omega)
  have hMb : s ^ s ≤ s ^ s * s.choose s := by
    rw [Nat.choose_self, mul_one]
  refine ⟨G_family_uniform (s ^ s) s s, ?_, G_family_uniformSpread hM hs le_rfl hMb⟩
  rw [isIntersecting_iff_noDisjoint_two]
  have h := G_family_noDisjoint (M := s ^ s) (r := 2) (h := s) le_rfl (by omega)
  have h2 : 2 + s - 2 = s := by omega
  rwa [h2] at h

/-- **Barrier Corollary (Refutation of `κ_disj(w, 2) = O(1)`):**
For EVERY real constant `C`, there exists a finite `w`-uniform intersecting family `F`
and a probability distribution `μ` on `F` that is `κ`-spread with `κ > C`. -/
theorem exists_intersecting_spread_gt (C : ℝ) :
    ∃ (n w : ℕ) (F : Finset (Finset (Fin n))) (μ : Finset (Fin n) → ℝ) (κ : ℝ),
      IsUniform F w ∧ IsIntersecting F ∧ IsSpreadDist F μ κ ∧ C < κ := by
  obtain ⟨m, hm⟩ := exists_nat_gt C
  let s : ℕ := max 2 (m + 2)
  have hs : 2 ≤ s := le_max_left _ _
  have hC_lt : C < (s : ℝ) - 1 := by
    have h1 : (m + 2 : ℕ) ≤ s := le_max_right _ _
    have h2 : (m : ℝ) + 2 ≤ (s : ℝ) := by exact_mod_cast h1
    linarith
  let e : Fin (s ^ s) × Fin s ≃ Fin (s ^ s * s) := finProdFinEquiv
  let F0 := G_family (s ^ s) s s
  let F : Finset (Finset (Fin (s ^ s * s))) := F0.image (Finset.map e.toEmbedding)
  have hmap_inj : Function.Injective (Finset.map e.toEmbedding) := Finset.map_injective e.toEmbedding
  rcases G_intersecting_spread hs with ⟨hunif0, hint0, hsp0⟩
  let κ : ℝ := ((s ^ s : ℕ) * s : ℝ) / ((s ^ s + s - 1 : ℕ) : ℝ)
  have hκ_gt : (s : ℝ) - 1 < κ := by
    have hss : s ^ 2 ≤ s ^ s := Nat.pow_le_pow_right (by omega) hs
    have hss_pos : (0 : ℝ) < ((s ^ s + s - 1 : ℕ) : ℝ) := by
      have : 0 < s ^ s + s - 1 := by
        have := Nat.one_le_pow s s (by omega)
        omega
      exact Nat.cast_pos.mpr this
    rw [lt_div_iff₀ hss_pos]
    have hcast : ((s ^ s + s - 1 : ℕ) : ℝ) = (s ^ s : ℝ) + (s : ℝ) - 1 := by
      have : 1 ≤ s ^ s + s := by
        have := Nat.one_le_pow s s (by omega)
        omega
      rw [Nat.cast_sub this]
      push_cast
      ring
    rw [hcast]
    have hs_ge : (2 : ℝ) ≤ (s : ℝ) := by exact_mod_cast hs
    have hss_R : (s : ℝ) ^ 2 ≤ ((s ^ s : ℕ) : ℝ) := by exact_mod_cast hss
    push_cast at hss_R ⊢
    nlinarith
  have hsp : IsUniformSpread F κ := by
    rcases hsp0 with ⟨hne0, hκp, hsp0'⟩
    refine ⟨hne0.image _, hκp, ?_⟩
    intro S hS
    let S0 : Finset (Fin (s ^ s) × Fin s) := S.map e.symm.toEmbedding
    have hS0_ne : S0.Nonempty := hS.map
    have hS0_card : S0.card = S.card := Finset.card_map _
    have hF_card : F.card = F0.card := Finset.card_image_of_injective _ hmap_inj
    have hfilt_card :
        (F.filter (fun A => S ⊆ A)).card = (F0.filter (fun A => S0 ⊆ A)).card := by
      rw [Finset.filter_image, Finset.card_image_of_injective _ hmap_inj]
      congr 1
      ext A
      simp only [Finset.mem_filter, S0]
      refine and_congr_right fun _ => ?_
      constructor
      · intro h x hx
        rcases Finset.mem_map.mp hx with ⟨y, hyS, rfl⟩
        have hyA : y ∈ A.map e.toEmbedding := h hyS
        rcases Finset.mem_map.mp hyA with ⟨z, hzA, rfl⟩
        simpa using hzA
      · intro h y hyS
        have : e.symm y ∈ A := h (Finset.mem_map.mpr ⟨y, hyS, rfl⟩)
        exact Finset.mem_map.mpr ⟨e.symm y, this, by simp⟩
    rw [hfilt_card, hF_card, ← hS0_card]
    exact hsp0' S0 hS0_ne
  refine ⟨s ^ s * s, s + s ^ s - 1, F, (fun _ => (F.card : ℝ)⁻¹), κ, ?_, ?_, hsp.to_isSpreadDist,
    hC_lt.trans hκ_gt⟩
  · intro A hA
    rcases Finset.mem_image.mp hA with ⟨A0, hA0, rfl⟩
    rw [Finset.card_map]
    exact hunif0 A0 hA0
  · intro A hA B hB
    rcases Finset.mem_image.mp hA with ⟨A0, hA0, rfl⟩
    rcases Finset.mem_image.mp hB with ⟨B0, hB0, rfl⟩
    rcases hint0 A0 hA0 B0 hB0 with ⟨x, hx⟩
    exact ⟨e x, Finset.mem_inter.mpr ⟨Finset.mem_map_of_mem _ (Finset.mem_inter.mp hx).1,
      Finset.mem_map_of_mem _ (Finset.mem_inter.mp hx).2⟩⟩

end SunflowerSpread
