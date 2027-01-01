/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Combinatorics.ContinuousTuranGrid
public import MathlibExt.Combinatorics.ContinuousTuranMonotonicity
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.Analysis.Convex.Segment
public import Mathlib.Analysis.Asymptotics.Theta
public import Mathlib.Computability.Ackermann
public import MathlibExt.Combinatorics.ContinuousTuranRectangleAlteration
public import MathlibExt.Combinatorics.ContinuousTuranDiscreteLowerBound
public import MathlibExt.Combinatorics.ContinuousTuranPlanarIncrement
public import MathlibExt.Combinatorics.ContinuousTuranProjection
public import MathlibExt.Combinatorics.ContinuousTuranStaircase
public import MathlibExt.Combinatorics.ContinuousTuranSuperadditivity
public import MathlibExt.Combinatorics.ContinuousTuran
public import MathlibExt.Combinatorics.ContinuousTuranOpxUnionSegmentLe
public import MathlibExt.Combinatorics.ContinuousTuranOpxDDilateLe
public import MathlibExt.Combinatorics.ContinuousTuranOpxGridTwoColumnsIsTheta
public import MathlibExt.Combinatorics.ContinuousTuranOpxDRationalPointsEmbedIsTheta
public import MathlibExt.Combinatorics.ContinuousTuranOpxDilateLe
public import MathlibExt.Combinatorics.ContinuousTuranOpxGridIsBigO
public import MathlibExt.Combinatorics.ContinuousTuranExistsOpxIsBigORpow
public import MathlibExt.Combinatorics.ContinuousTuranOpxRationalPointsIsTheta

/-!
# Upper bound for higher-dimensional permutation-type patterns

`opxD_permutation_pattern_le` bounds the continuous Turán number of a finite pattern of `k`
points in `ℝ^d` with pairwise distinct coordinates and consecutive coordinate gaps at most `c` by
`K * 2 ^ (C * k) * n ^ (d - 1)`, where `C` depends only on `d` and `K` only on `d` and `c`.

The proof first bounds the number of points of a subset of `[0, n)^d` that avoids the
`k × ⋯ × k` grid as an interval minor, following Section 4.1 of Geneson and Tian, *Extremal
functions of forbidden multidimensional matrices* (arXiv:1506.03874). The cube is split into
blocks. Blocks with few distinct values in every coordinate are counted through the contracted
set. The other blocks are counted through lines with many points in thin slabs, using a halving
recursion over the slab width. The continuous bound then follows by averaging over translates of
a lattice of mesh `c`: a grid of lattice points in an open set yields a copy of the pattern.

## References

* Jesse Geneson, *Continuous Turán Numbers*, INTEGERS 24 (2024), Article A1, Corollary 5.12
  (`integers-2024-A1-cor-5-12`).
-/

namespace MetaMathlibExt

@[expose] public section

section Helpers

open Finset

variable {ι : Type*}

/-- `A` contains a grid of type `κ`: a choice of points of `A`, one per grid cell, whose `i`-th
coordinates strictly increase with the `i`-th grid index. -/
private def HasGrid (A : Finset (ι → ℕ)) (κ : ι → ℕ) : Prop :=
  ∃ g : (ι → ℕ) → ι → ℕ, (∀ j, (∀ i, j i < κ i) → g j ∈ A) ∧
    ∀ j j', (∀ i, j i < κ i) → (∀ i, j' i < κ i) → ∀ i, j i < j' i → g j i < g j' i

private theorem HasGrid.transfer {A B : Finset (ι → ℕ)} {κ : ι → ℕ} (h : HasGrid B κ)
    (φ : (ι → ℕ) → ι → ℕ) (hφ : ∀ b ∈ B, φ b ∈ A)
    (hmono : ∀ b ∈ B, ∀ b' ∈ B, ∀ i, b i < b' i → φ b i < φ b' i) : HasGrid A κ := by
  obtain ⟨g, hg, hlt⟩ := h
  exact ⟨fun j => φ (g j), fun j hj => hφ _ (hg j hj),
    fun j j' hj hj' i hi => hmono _ (hg j hj) _ (hg j' hj') i (hlt j j' hj hj' i hi)⟩

private theorem HasGrid.mono {A B : Finset (ι → ℕ)} {κ : ι → ℕ} (h : HasGrid B κ)
    (hBA : B ⊆ A) : HasGrid A κ :=
  h.transfer id (fun _ hb => hBA hb) (fun _ _ _ _ _ h => h)

private theorem eq_empty_of_not_hasGrid [IsEmpty ι] {A : Finset (ι → ℕ)} {κ : ι → ℕ}
    (h : ¬ HasGrid A κ) : A = ∅ := by
  by_contra hne
  obtain ⟨a, ha⟩ := Finset.nonempty_iff_ne_empty.2 hne
  exact h ⟨fun _ => a, fun _ _ => ha, fun _ _ _ _ i => isEmptyElim i⟩

private theorem hasGrid_zero [Nonempty ι] (A : Finset (ι → ℕ)) : HasGrid A (fun _ => 0) := by
  refine ⟨fun _ => 0, fun j hj => ?_, fun j _ hj _ i _ => ?_⟩
  · obtain ⟨i⟩ := ‹Nonempty ι›
    exact absurd (hj i) (Nat.not_lt_zero _)
  · exact absurd (hj i) (Nat.not_lt_zero _)

/-- The line through `a` in direction `ℓ`, recorded by the other coordinates. -/
private def line (ℓ : ι) (a : ι → ℕ) : {i // i ≠ ℓ} → ℕ := fun i => a i

variable [DecidableEq ι]

/-- The point of the line `L` whose `ℓ`-th coordinate is `r`. -/
private def glue (ℓ : ι) (L : {i // i ≠ ℓ} → ℕ) (r : ℕ) : ι → ℕ :=
  fun i => if h : i = ℓ then r else L ⟨i, h⟩

private theorem line_glue (ℓ : ι) (L : {i // i ≠ ℓ} → ℕ) (r : ℕ) : line ℓ (glue ℓ L r) = L := by
  funext i
  simp [line, glue, i.2]

private theorem glue_self (ℓ : ι) (L : {i // i ≠ ℓ} → ℕ) (r : ℕ) : glue ℓ L r ℓ = r := by
  simp [glue]

private theorem glue_line (ℓ : ι) (a : ι → ℕ) : glue ℓ (line ℓ a) (a ℓ) = a := by
  funext i
  by_cases h : i = ℓ
  · subst h
    simp [glue]
  · simp [glue, line, h]

omit [DecidableEq ι] in
private theorem eq_of_line_eq {ℓ : ι} {a b : ι → ℕ} (h1 : line ℓ a = line ℓ b) (h2 : a ℓ = b ℓ) :
    a = b := by
  classical
  rw [← glue_line ℓ a, ← glue_line ℓ b, h1, h2]

/-- Lifting a lower-dimensional grid of lines to a grid of points, layer by layer. -/
private theorem hasGrid_lift (ℓ : ι) {A : Finset (ι → ℕ)} {B : Finset ({i // i ≠ ℓ} → ℕ)}
    {κ : ι → ℕ} {m : ℕ} (hB : HasGrid B (fun i => κ i)) (h : ({i // i ≠ ℓ} → ℕ) → ℕ → ι → ℕ)
    (hmem : ∀ L ∈ B, ∀ r < m, h L r ∈ A ∧ line ℓ (h L r) = L)
    (hord : ∀ L ∈ B, ∀ L' ∈ B, ∀ r r', r' < m → r < r' → h L r ℓ < h L' r' ℓ) :
    HasGrid A (Function.update κ ℓ m) := by
  obtain ⟨g, hg, hlt⟩ := hB
  have hr : ∀ j : ι → ℕ, (∀ i, j i < Function.update κ ℓ m i) →
      (∀ i : {i // i ≠ ℓ}, j i < κ i) ∧ j ℓ < m := by
    intro j hj
    refine ⟨fun i => ?_, by simpa using hj ℓ⟩
    have := hj i
    rwa [Function.update_of_ne i.2] at this
  refine ⟨fun j => h (g (fun i => j i)) (j ℓ), fun j hj => ?_, fun j j' hj hj' i hi => ?_⟩
  · exact (hmem _ (hg _ (hr j hj).1) _ (hr j hj).2).1
  · obtain ⟨hj1, hj2⟩ := hr j hj
    obtain ⟨hj1', hj2'⟩ := hr j' hj'
    by_cases hiℓ : i = ℓ
    · subst hiℓ
      exact hord _ (hg _ hj1) _ (hg _ hj1') _ _ hj2' hi
    · have e1 := congrFun (hmem _ (hg _ hj1) _ hj2).2 ⟨i, hiℓ⟩
      have e2 := congrFun (hmem _ (hg _ hj1') _ hj2').2 ⟨i, hiℓ⟩
      simp only [line] at e1 e2
      simp only
      rw [e1, e2]
      exact hlt _ _ hj1 hj1' ⟨i, hiℓ⟩ hi

/-- Reflection of the `ℓ`-th coordinate inside `[0, T)`. -/
private def refl (ℓ : ι) (T : ℕ) (a : ι → ℕ) : ι → ℕ := Function.update a ℓ (T - 1 - a ℓ)

private theorem refl_apply_self (ℓ : ι) (T : ℕ) (a : ι → ℕ) : refl ℓ T a ℓ = T - 1 - a ℓ := by
  simp [refl]

private theorem refl_apply_ne {ℓ i : ι} (h : i ≠ ℓ) (T : ℕ) (a : ι → ℕ) : refl ℓ T a i = a i := by
  simp [refl, Function.update_of_ne h]

private theorem line_refl (ℓ : ι) (T : ℕ) (a : ι → ℕ) : line ℓ (refl ℓ T a) = line ℓ a := by
  funext i
  exact refl_apply_ne i.2 T a

private theorem refl_refl (ℓ : ι) {T : ℕ} {a : ι → ℕ} (ha : a ℓ < T) :
    refl ℓ T (refl ℓ T a) = a := by
  apply eq_of_line_eq
  · rw [line_refl, line_refl]
  · rw [refl_apply_self, refl_apply_self]
    omega

variable [Fintype ι]

private theorem hasGrid_of_refl (ℓ : ι) {A : Finset (ι → ℕ)} {T : ℕ} (hA : ∀ a ∈ A, a ℓ < T)
    {κ : ι → ℕ} (h : HasGrid (A.image (refl ℓ T)) κ) : HasGrid A κ := by
  obtain ⟨g, hg, hlt⟩ := h
  let fl : (ι → ℕ) → ι → ℕ := fun j => Function.update j ℓ (κ ℓ - 1 - j ℓ)
  have hfl : ∀ j, (∀ i, j i < κ i) → ∀ i, fl j i < κ i := by
    intro j hj i
    by_cases h : i = ℓ
    · subst h
      have := hj i
      simp only [fl, Function.update_self]
      omega
    · simp only [fl, Function.update_of_ne h]
      exact hj i
  have hgA : ∀ j, (∀ i, j i < κ i) → g (fl j) ℓ < T := by
    intro j hj
    obtain ⟨a, ha, he⟩ := Finset.mem_image.1 (hg _ (hfl j hj))
    rw [← he, refl_apply_self]
    have := hA a ha
    omega
  refine ⟨fun j => refl ℓ T (g (fl j)), fun j hj => ?_, fun j j' hj hj' i hi => ?_⟩
  · obtain ⟨a, ha, he⟩ := Finset.mem_image.1 (hg _ (hfl j hj))
    simp only
    rw [← he, refl_refl ℓ (hA a ha)]
    exact ha
  · by_cases h : i = ℓ
    · subst h
      have hj1 := hj' i
      have hlt' := hlt _ _ (hfl j' hj') (hfl j hj) i
        (by simp only [fl, Function.update_self]; omega)
      have h1 := hgA j hj
      have h2 := hgA j' hj'
      simp only [refl_apply_self]
      omega
    · have := hlt _ _ (hfl j hj) (hfl j' hj') i (by simpa [fl, Function.update_of_ne h] using hi)
      simpa [refl_apply_ne h] using this

omit [DecidableEq ι] in
/-- Transfer of a grid through a choice of preimages. -/
private theorem HasGrid.of_image {A : Finset (ι → ℕ)} {κ : ι → ℕ} (f : (ι → ℕ) → ι → ℕ)
    (h : HasGrid (A.image f) κ)
    (hmono : ∀ a ∈ A, ∀ a' ∈ A, ∀ i, f a i < f a' i → a i < a' i) : HasGrid A κ := by
  classical
  refine h.transfer (fun b => if hb : ∃ a ∈ A, f a = b then hb.choose else 0) ?_ ?_
  · intro b hb
    have hb' : ∃ a ∈ A, f a = b := by simpa using hb
    rw [dite_eq_left hb']
    exact hb'.choose_spec.1
  · intro b hb b' hb' i hi
    have h1 : ∃ a ∈ A, f a = b := by simpa using hb
    have h2 : ∃ a ∈ A, f a = b' := by simpa using hb'
    rw [dite_eq_left h1, dite_eq_left h2]
    apply hmono _ h1.choose_spec.1 _ h2.choose_spec.1
    rw [h1.choose_spec.2, h2.choose_spec.2]
    exact hi

/-- The points of `A` on the line `L`. -/
private def fiber (ℓ : ι) (A : Finset (ι → ℕ)) (L : {i // i ≠ ℓ} → ℕ) : Finset (ι → ℕ) :=
  A.filter (fun a => line ℓ a = L)

/-- The lines in direction `ℓ` carrying at least `s` points of `A`. -/
private def rich (ℓ : ι) (A : Finset (ι → ℕ)) (s : ℕ) : Finset ({i // i ≠ ℓ} → ℕ) :=
  (A.image (line ℓ)).filter (fun L => s ≤ (fiber ℓ A L).card)

private theorem le_card_of_mem_rich {ℓ : ι} {A : Finset (ι → ℕ)} {s : ℕ} {L}
    (h : L ∈ rich ℓ A s) : s ≤ (fiber ℓ A L).card :=
  (Finset.mem_filter.1 h).2

private theorem mem_rich_of_le {ℓ : ι} {A : Finset (ι → ℕ)} {s : ℕ} (hs : 1 ≤ s) {L}
    (h : s ≤ (fiber ℓ A L).card) : L ∈ rich ℓ A s := by
  obtain ⟨a, ha⟩ := Finset.card_pos.1 (by omega : 0 < (fiber ℓ A L).card)
  rw [fiber, Finset.mem_filter] at ha
  exact Finset.mem_filter.2 ⟨Finset.mem_image.2 ⟨a, ha.1, ha.2⟩, h⟩

private theorem card_image_line_le (ℓ : ι) {A : Finset (ι → ℕ)} {κ : ι → ℕ} {n M : ℕ}
    (hM : ∀ B : Finset ({i // i ≠ ℓ} → ℕ), (∀ b ∈ B, ∀ i, b i < n) →
      ¬ HasGrid B (fun i => κ i) → B.card ≤ M)
    (hA : ∀ a ∈ A, ∀ i, i ≠ ℓ → a i < n) (hfree : ¬ HasGrid A (Function.update κ ℓ 1)) :
    (A.image (line ℓ)).card ≤ M := by
  classical
  apply hM
  · intro b hb i
    obtain ⟨a, ha, rfl⟩ := Finset.mem_image.1 hb
    exact hA a ha i i.2
  · intro hB
    apply hfree
    refine hasGrid_lift ℓ hB
      (fun L _ => if h : ∃ a ∈ A, line ℓ a = L then h.choose else 0) ?_ ?_
    · intro L hL r _
      have h : ∃ a ∈ A, line ℓ a = L := by simpa using hL
      rw [dite_eq_left h]
      exact h.choose_spec
    · intro _ _ _ _ r r' hr' hrr'
      omega

private theorem glue_mem_of_card (ℓ : ι) {A : Finset (ι → ℕ)} {t : ℕ} (hA : ∀ a ∈ A, a ℓ < t)
    {L : {i // i ≠ ℓ} → ℕ} (hL : t ≤ (fiber ℓ A L).card) {r : ℕ} (hr : r < t) :
    glue ℓ L r ∈ A := by
  have hinj : Set.InjOn (fun a : ι → ℕ => a ℓ) (fiber ℓ A L : Set (ι → ℕ)) := by
    intro a ha b hb hab
    rw [Finset.mem_coe, fiber, Finset.mem_filter] at ha hb
    exact eq_of_line_eq (ha.2.trans hb.2.symm) hab
  have hsub : (fiber ℓ A L).image (fun a => a ℓ) ⊆ Finset.range t := by
    intro x hx
    obtain ⟨a, ha, rfl⟩ := Finset.mem_image.1 hx
    exact Finset.mem_range.2 (hA a (Finset.mem_filter.1 ha).1)
  have heq : (fiber ℓ A L).image (fun a => a ℓ) = Finset.range t :=
    Finset.eq_of_subset_of_card_le hsub
      (by rw [Finset.card_range, Finset.card_image_of_injOn hinj]; exact hL)
  have hmem : r ∈ (fiber ℓ A L).image (fun a => a ℓ) := heq ▸ Finset.mem_range.2 hr
  obtain ⟨a, ha, har⟩ := Finset.mem_image.1 hmem
  rw [fiber, Finset.mem_filter] at ha
  rw [← ha.2, ← har, glue_line]
  exact ha.1

/-- Adding a top layer: the lower-half points whose lines also meet the upper half. -/
private theorem hasGrid_top (ℓ : ι) {A : Finset (ι → ℕ)} {t l : ℕ} (hl : 1 ≤ l) {κ : ι → ℕ}
    (h : HasGrid (A.filter (fun a => a ℓ < t ∧ ∃ b ∈ A, line ℓ b = line ℓ a ∧ t ≤ b ℓ))
      (Function.update κ ℓ l)) : HasGrid A (Function.update κ ℓ (l + 1)) := by
  classical
  obtain ⟨g, hg, hlt⟩ := h
  set Ac := A.filter (fun a => a ℓ < t ∧ ∃ b ∈ A, line ℓ b = line ℓ a ∧ t ≤ b ℓ) with hAc
  let up : (ι → ℕ) → ι → ℕ := fun a =>
    if h : ∃ b ∈ A, line ℓ b = line ℓ a ∧ t ≤ b ℓ then h.choose else 0
  have hup : ∀ a ∈ Ac, up a ∈ A ∧ line ℓ (up a) = line ℓ a ∧ t ≤ up a ℓ := by
    intro a ha
    have h' := (Finset.mem_filter.1 ha).2.2
    simp only [up]
    rw [dite_eq_left h']
    exact h'.choose_spec
  have hcoord : ∀ a ∈ Ac, ∀ i, i ≠ ℓ → up a i = a i := fun a ha i hi =>
    congrFun (hup a ha).2.1 ⟨i, hi⟩
  have hAcl : ∀ a ∈ Ac, a ℓ < t := fun a ha => (Finset.mem_filter.1 ha).2.1
  let w : (ι → ℕ) → ι → ℕ := fun j => if j ℓ < l then j else Function.update j ℓ 0
  have hw : ∀ j : ι → ℕ, (∀ i, j i < Function.update κ ℓ (l + 1) i) →
      ∀ i, w j i < Function.update κ ℓ l i := by
    intro j hj i
    by_cases h : i = ℓ
    · subst h
      by_cases hjl : j i < l
      · simp only [w, ite_eq_left hjl, Function.update_self]
        exact hjl
      · simp only [w, ite_eq_right hjl, Function.update_self]
        omega
    · have := hj i
      rw [Function.update_of_ne h] at this
      by_cases hjl : j ℓ < l
      · simp only [w, ite_eq_left hjl, Function.update_of_ne h]
        exact this
      · simp only [w, ite_eq_right hjl, Function.update_of_ne h]
        exact this
  have hwi : ∀ j : ι → ℕ, ∀ i, i ≠ ℓ → w j i = j i := by
    intro j i h
    by_cases hjl : j ℓ < l
    · simp only [w, ite_eq_left hjl]
    · simp only [w, ite_eq_right hjl, Function.update_of_ne h]
  let G : (ι → ℕ) → ι → ℕ := fun j => if j ℓ < l then g j else up (g (w j))
  have hGi : ∀ j : ι → ℕ, (∀ i, j i < Function.update κ ℓ (l + 1) i) → ∀ i, i ≠ ℓ →
      G j i = g (w j) i := by
    intro j hj i h
    by_cases hjl : j ℓ < l
    · simp only [G, w, ite_eq_left hjl]
    · simp only [G, ite_eq_right hjl]
      exact hcoord _ (hg _ (hw j hj)) i h
  refine ⟨G, fun j hj => ?_, fun j j' hj hj' i hi => ?_⟩
  · by_cases hjl : j ℓ < l
    · simp only [G, ite_eq_left hjl]
      have := hg _ (hw j hj)
      simp only [w, ite_eq_left hjl] at this
      exact (Finset.mem_filter.1 this).1
    · simp only [G, ite_eq_right hjl]
      exact (hup _ (hg _ (hw j hj))).1
  · by_cases h : i = ℓ
    · subst h
      have hj'l := hj' i
      simp only [Function.update_self] at hj'l
      by_cases hjl : j i < l
      · by_cases hjl' : j' i < l
        · simp only [G, ite_eq_left hjl, ite_eq_left hjl']
          have := hlt _ _ (hw j hj) (hw j' hj') i (by simpa [w, hjl, hjl'] using hi)
          simpa [w, hjl, hjl'] using this
        · simp only [G, ite_eq_left hjl, ite_eq_right hjl']
          have e1 := hg _ (hw j hj)
          simp only [w, ite_eq_left hjl] at e1
          exact (hAcl _ e1).trans_le (hup _ (hg _ (hw j' hj'))).2.2
      · omega
    · rw [hGi j hj i h, hGi j' hj' i h]
      exact hlt _ _ (hw j hj) (hw j' hj') i (by rw [hwi j i h, hwi j' i h]; exact hi)


/-- Points of the lower half `[0, t)` in direction `ℓ`. -/
private def lowPart (ℓ : ι) (t : ℕ) (X : Finset (ι → ℕ)) : Finset (ι → ℕ) :=
  X.filter (fun a => a ℓ < t)

/-- Points of the lower half whose line also meets the upper half. -/
private def topPart (ℓ : ι) (t : ℕ) (X : Finset (ι → ℕ)) : Finset (ι → ℕ) :=
  X.filter (fun a => a ℓ < t ∧ ∃ b ∈ X, line ℓ b = line ℓ a ∧ t ≤ b ℓ)

private theorem mem_rich_low_or_top (ℓ : ι) {X : Finset (ι → ℕ)} {t e : ℕ}
    {L : {i // i ≠ ℓ} → ℕ} (hL : 2 ^ e ≤ (fiber ℓ X L).card)
    (hlow : 2 ^ (e - 1) ≤ ((fiber ℓ X L).filter (fun a => a ℓ < t)).card) :
    L ∈ rich ℓ (lowPart ℓ t X) (2 ^ e) ∪ rich ℓ (topPart ℓ t X) (2 ^ (e - 1)) := by
  by_cases hb : ∃ b ∈ X, line ℓ b = L ∧ t ≤ b ℓ
  · refine Finset.mem_union_right _ (mem_rich_of_le Nat.one_le_two_pow (hlow.trans ?_))
    apply Finset.card_le_card
    intro a ha
    simp only [fiber, Finset.mem_filter] at ha
    obtain ⟨b, hbX, hbL, hbt⟩ := hb
    simp only [fiber, topPart, Finset.mem_filter]
    exact ⟨⟨ha.1.1, ha.2, b, hbX, hbL.trans ha.1.2.symm, hbt⟩, ha.1.2⟩
  · refine Finset.mem_union_left _ (mem_rich_of_le Nat.one_le_two_pow (hL.trans ?_))
    apply Finset.card_le_card
    intro a ha
    simp only [fiber, Finset.mem_filter] at ha
    simp only [fiber, lowPart, Finset.mem_filter]
    refine ⟨⟨ha.1, ?_⟩, ha.2⟩
    by_contra hat
    exact hb ⟨a, ha.1, ha.2, not_lt.1 hat⟩

/-- Lemma 4.4 of Geneson–Tian: lines with many points in a thin slab avoiding a grid. -/
private theorem rich_bound (ℓ : ι) {κ : ι → ℕ} {n M : ℕ}
    (hM : ∀ B : Finset ({i // i ≠ ℓ} → ℕ), (∀ b ∈ B, ∀ i, b i < n) →
      ¬ HasGrid B (fun i => κ i) → B.card ≤ M) :
    ∀ l, 1 ≤ l → ∀ e e', l - 1 ≤ e → ∀ A : Finset (ι → ℕ),
      (∀ a ∈ A, a ℓ < 2 ^ (e + e') ∧ ∀ i, i ≠ ℓ → a i < n) →
      ¬ HasGrid A (Function.update κ ℓ l) →
      (rich ℓ A (2 ^ e)).card * 2 ^ e ≤ 2 ^ (l - 1) * (2 ^ (e + e')) ^ 2 * M := by
  intro l hl
  induction l, hl using Nat.le_induction with
  | base =>
    intro e e' _ A hA hfree
    have h1 : (rich ℓ A (2 ^ e)).card ≤ M :=
      (Finset.card_filter_le _ _).trans
        (card_image_line_le ℓ hM (fun a ha => (hA a ha).2) hfree)
    have h2 : 2 ^ e ≤ (2 ^ (e + e')) ^ 2 := by
      calc 2 ^ e ≤ 2 ^ (e + e') := Nat.pow_le_pow_right (by norm_num) (by omega)
        _ ≤ (2 ^ (e + e')) ^ 2 := Nat.le_self_pow (by norm_num) _
    calc (rich ℓ A (2 ^ e)).card * 2 ^ e ≤ M * (2 ^ (e + e')) ^ 2 := Nat.mul_le_mul h1 h2
      _ = 2 ^ (1 - 1) * (2 ^ (e + e')) ^ 2 * M := by simp [mul_comm]
  | succ l hl ih =>
    intro e e' hle
    induction e' with
    | zero =>
      intro A hA hfree
      have hcard : (rich ℓ A (2 ^ e)).card ≤ M := by
        apply hM
        · intro b hb i
          obtain ⟨a, ha, rfl⟩ := Finset.mem_image.1 (Finset.mem_filter.1 hb).1
          exact (hA a ha).2 i i.2
        · intro hB
          apply hfree
          refine hasGrid_lift ℓ hB (glue ℓ) (fun L hL r hr => ⟨?_, line_glue ℓ L r⟩) ?_
          · refine glue_mem_of_card ℓ (t := 2 ^ e) (fun a ha => by simpa using (hA a ha).1)
              (le_card_of_mem_rich hL) ?_
            have h1 : l < 2 ^ l := Nat.lt_two_pow_self
            have h2 : 2 ^ l ≤ 2 ^ e := Nat.pow_le_pow_right (by norm_num) (by omega)
            omega
          · intro L _ L' _ r r' _ hrr'
            rw [glue_self, glue_self]
            exact hrr'
      have hpow : 2 ^ e ≤ 2 ^ (l + 1 - 1) * (2 ^ (e + 0)) ^ 2 := by
        rw [add_zero, sq]
        calc 2 ^ e ≤ 2 ^ e * 2 ^ e := Nat.le_mul_of_pos_left _ (by positivity)
          _ ≤ 2 ^ (l + 1 - 1) * (2 ^ e * 2 ^ e) := Nat.le_mul_of_pos_left _ (by positivity)
      calc (rich ℓ A (2 ^ e)).card * 2 ^ e ≤ M * 2 ^ e := Nat.mul_le_mul_right _ hcard
        _ ≤ M * (2 ^ (l + 1 - 1) * (2 ^ (e + 0)) ^ 2) := Nat.mul_le_mul_left _ hpow
        _ = 2 ^ (l + 1 - 1) * (2 ^ (e + 0)) ^ 2 * M := by ring
    | succ e' ih' =>
      intro A hA hfree
      have he1 : 1 ≤ e := by omega
      set t := 2 ^ (e + e') with ht
      have h2t : 2 ^ (e + (e' + 1)) = 2 * t := by
        rw [ht, ← add_assoc, pow_succ, mul_comm]
      have ht' : 2 ^ (e - 1 + (e' + 1)) = t := by
        rw [ht]
        congr 1
        omega
      have hs : 2 ^ e = 2 * 2 ^ (e - 1) := by
        rw [← pow_succ']
        congr 1
        omega
      -- bounds for a generic slab `X ⊆ [0, 2t)`
      have hbound : ∀ X : Finset (ι → ℕ), (∀ a ∈ X, a ℓ < 2 * t ∧ ∀ i, i ≠ ℓ → a i < n) →
          ¬ HasGrid X (Function.update κ ℓ (l + 1)) →
          (rich ℓ (lowPart ℓ t X) (2 ^ e)).card * 2 ^ e ≤ 2 ^ l * t ^ 2 * M ∧
          (rich ℓ (topPart ℓ t X) (2 ^ (e - 1))).card * 2 ^ (e - 1) ≤
            2 ^ (l - 1) * t ^ 2 * M := by
        intro X hX hXfree
        constructor
        · have := ih' (lowPart ℓ t X) (fun a ha => by
            have ha' := Finset.mem_filter.1 ha
            exact ⟨ha'.2, (hX a ha'.1).2⟩) (fun h => hXfree (h.mono (Finset.filter_subset _ _)))
          simpa using this
        · have := ih (e - 1) (e' + 1) (by omega) (topPart ℓ t X) (fun a ha => by
            have ha' := Finset.mem_filter.1 ha
            exact ⟨ht'.symm ▸ ha'.2.1, (hX a ha'.1).2⟩)
            (fun h => hXfree (hasGrid_top ℓ hl h))
          rwa [ht'] at this
      have hA2 : ∀ a ∈ A, a ℓ < 2 * t ∧ ∀ i, i ≠ ℓ → a i < n := fun a ha => by
        rw [← h2t]
        exact hA a ha
      set A' := A.image (refl ℓ (2 * t)) with hA'
      have hA'2 : ∀ a ∈ A', a ℓ < 2 * t ∧ ∀ i, i ≠ ℓ → a i < n := by
        intro a ha
        obtain ⟨b, hb, rfl⟩ := Finset.mem_image.1 ha
        refine ⟨?_, fun i hi => ?_⟩
        · rw [refl_apply_self]
          have := (hA2 b hb).1
          omega
        · rw [refl_apply_ne hi]
          exact (hA2 b hb).2 i hi
      have hA'free : ¬ HasGrid A' (Function.update κ ℓ (l + 1)) := fun h =>
        hfree (hasGrid_of_refl ℓ (fun a ha => (hA2 a ha).1) h)
      obtain ⟨b1, b2⟩ := hbound A hA2 hfree
      obtain ⟨b3, b4⟩ := hbound A' hA'2 hA'free
      -- every rich line is rich in one of the four parts
      have hsub : rich ℓ A (2 ^ e) ⊆
          (rich ℓ (lowPart ℓ t A) (2 ^ e) ∪ rich ℓ (topPart ℓ t A) (2 ^ (e - 1))) ∪
          (rich ℓ (lowPart ℓ t A') (2 ^ e) ∪ rich ℓ (topPart ℓ t A') (2 ^ (e - 1))) := by
        intro L hL
        have htot := le_card_of_mem_rich hL
        have hsplit := Finset.card_filter_add_card_filter_not (s := fiber ℓ A L)
          (fun a => a ℓ < t)
        by_cases hlo : 2 ^ (e - 1) ≤ ((fiber ℓ A L).filter (fun a => a ℓ < t)).card
        · exact Finset.mem_union_left _ (mem_rich_low_or_top ℓ htot hlo)
        · have hinj : Set.InjOn (refl ℓ (2 * t)) (fiber ℓ A L : Set (ι → ℕ)) := by
            intro a ha b hb hab
            rw [Finset.mem_coe, fiber, Finset.mem_filter] at ha hb
            rw [← refl_refl ℓ (hA2 a ha.1).1, hab, refl_refl ℓ (hA2 b hb.1).1]
          have hmaps : ∀ a ∈ fiber ℓ A L, refl ℓ (2 * t) a ∈ fiber ℓ A' L := by
            intro a ha
            rw [fiber, Finset.mem_filter] at ha ⊢
            exact ⟨Finset.mem_image_of_mem _ ha.1, (line_refl ℓ _ a).trans ha.2⟩
          have htot' : 2 ^ e ≤ (fiber ℓ A' L).card :=
            htot.trans (Finset.card_le_card_of_injOn _ hmaps hinj)
          have hup : 2 ^ (e - 1) ≤ ((fiber ℓ A' L).filter (fun a => a ℓ < t)).card := by
            have h1 : 2 ^ (e - 1) ≤ ((fiber ℓ A L).filter (fun a => ¬ a ℓ < t)).card := by
              omega
            refine h1.trans (Finset.card_le_card_of_injOn _ ?_ (hinj.mono ?_))
            · intro a ha
              rw [Finset.mem_coe, Finset.mem_filter] at ha
              rw [Finset.mem_coe, Finset.mem_filter]
              refine ⟨hmaps a ha.1, ?_⟩
              rw [refl_apply_self]
              have := (hA2 a (Finset.mem_filter.1 ha.1).1).1
              omega
            · intro a ha
              rw [Finset.mem_coe, Finset.mem_filter] at ha
              exact ha.1
          exact Finset.mem_union_right _ (mem_rich_low_or_top ℓ htot' hup)
      have hc := Finset.card_le_card hsub
      have hc2 : (rich ℓ A (2 ^ e)).card ≤
          (rich ℓ (lowPart ℓ t A) (2 ^ e)).card + (rich ℓ (topPart ℓ t A) (2 ^ (e - 1))).card +
          ((rich ℓ (lowPart ℓ t A') (2 ^ e)).card +
            (rich ℓ (topPart ℓ t A') (2 ^ (e - 1))).card) :=
        hc.trans ((Finset.card_union_le _ _).trans
          (Nat.add_le_add (Finset.card_union_le _ _) (Finset.card_union_le _ _)))
      have hl2 : 2 ^ l = 2 * 2 ^ (l - 1) := by
        rw [← pow_succ']
        congr 1
        omega
      have key : (rich ℓ A (2 ^ e)).card * 2 ^ e ≤ 8 * (2 ^ (l - 1) * t ^ 2 * M) := by
        calc (rich ℓ A (2 ^ e)).card * 2 ^ e
            ≤ ((rich ℓ (lowPart ℓ t A) (2 ^ e)).card +
                (rich ℓ (topPart ℓ t A) (2 ^ (e - 1))).card +
                ((rich ℓ (lowPart ℓ t A') (2 ^ e)).card +
                  (rich ℓ (topPart ℓ t A') (2 ^ (e - 1))).card)) * 2 ^ e :=
              Nat.mul_le_mul_right _ hc2
          _ = (rich ℓ (lowPart ℓ t A) (2 ^ e)).card * 2 ^ e +
                2 * ((rich ℓ (topPart ℓ t A) (2 ^ (e - 1))).card * 2 ^ (e - 1)) +
                ((rich ℓ (lowPart ℓ t A') (2 ^ e)).card * 2 ^ e +
                  2 * ((rich ℓ (topPart ℓ t A') (2 ^ (e - 1))).card * 2 ^ (e - 1))) := by
              rw [hs]
              ring
          _ ≤ 2 ^ l * t ^ 2 * M + 2 * (2 ^ (l - 1) * t ^ 2 * M) +
                (2 ^ l * t ^ 2 * M + 2 * (2 ^ (l - 1) * t ^ 2 * M)) := by
              gcongr
          _ = 8 * (2 ^ (l - 1) * t ^ 2 * M) := by
              rw [hl2]
              ring
      calc (rich ℓ A (2 ^ e)).card * 2 ^ e ≤ 8 * (2 ^ (l - 1) * t ^ 2 * M) := key
        _ = 2 ^ (l + 1 - 1) * (2 ^ (e + (e' + 1))) ^ 2 * M := by
          rw [h2t, Nat.add_sub_cancel, hl2]
          ring

/-- Lemma 4.2 of Geneson–Tian: splitting a cube into blocks of side `t`. -/
private theorem card_le_blocks {k n t s M F : ℕ} (ht : 0 < t) (hs : 1 ≤ s)
    (hM : ∀ B : Finset (ι → ℕ), (∀ b ∈ B, ∀ i, b i < n) → ¬ HasGrid B (fun _ => k) →
      B.card ≤ M)
    (hF : ∀ ℓ : ι, ∀ T : Finset (ι → ℕ), (∀ a ∈ T, a ℓ < t ∧ ∀ i, i ≠ ℓ → a i < n) →
      ¬ HasGrid T (fun _ => k) → (rich ℓ T s).card ≤ F)
    (A : Finset (ι → ℕ)) (hA : ∀ a ∈ A, ∀ i, a i < t * n) (hfree : ¬ HasGrid A (fun _ => k)) :
    A.card ≤ s ^ Fintype.card ι * M + t ^ Fintype.card ι * (Fintype.card ι * n * F) := by
  classical
  let blk : (ι → ℕ) → ι → ℕ := fun a i => a i / t
  set B := A.image blk with hB
  let Ab : (ι → ℕ) → Finset (ι → ℕ) := fun b => A.filter (fun a => blk a = b)
  have hdiv : ∀ a a' : ι → ℕ, ∀ i, blk a i < blk a' i → a i < a' i := by
    intro a a' i h
    by_contra h'
    exact absurd (Nat.div_le_div_right (c := t) (not_lt.1 h')) (not_le.2 h)
  have hBn : ∀ b ∈ B, ∀ i, b i < n := by
    intro b hb i
    obtain ⟨a, ha, rfl⟩ := Finset.mem_image.1 hb
    exact Nat.div_lt_of_lt_mul (hA a ha i)
  have hBfree : ∀ B' ⊆ B, ¬ HasGrid B' (fun _ => k) := fun B' hB' h =>
    hfree ((h.mono hB').of_image blk (fun a _ a' _ i hi => hdiv a a' i hi))
  have hprod : ∀ b, (Ab b).card ≤ ∏ i, ((Ab b).image (fun a => a i)).card := by
    intro b
    rw [← Fintype.card_piFinset]
    apply Finset.card_le_card
    intro a ha
    rw [Fintype.mem_piFinset]
    intro i
    exact Finset.mem_image_of_mem _ ha
  have himg : ∀ b, ∀ i, ((Ab b).image (fun a => a i)).card ≤ t := by
    intro b i
    calc ((Ab b).image (fun a => a i)).card ≤ (Finset.Ico (b i * t) (b i * t + t)).card := by
          apply Finset.card_le_card
          intro x hx
          obtain ⟨a, ha, rfl⟩ := Finset.mem_image.1 hx
          have hai : a i / t = b i := congrFun (Finset.mem_filter.1 ha).2 i
          rw [Finset.mem_Ico, ← hai]
          exact ⟨Nat.div_mul_le_self _ _, Nat.lt_div_mul_add ht⟩
      _ = t := by simp
  have hsum : A.card = ∑ b ∈ B, (Ab b).card := Finset.card_eq_sum_card_image blk A
  rw [hsum, ← Finset.sum_filter_add_sum_filter_not B
    (fun b => ∀ i, ((Ab b).image (fun a => a i)).card < s)]
  apply Nat.add_le_add
  · calc ∑ b ∈ B.filter (fun b => ∀ i, ((Ab b).image (fun a => a i)).card < s), (Ab b).card
        ≤ ∑ b ∈ B.filter (fun b => ∀ i, ((Ab b).image (fun a => a i)).card < s),
            s ^ Fintype.card ι := by
          apply Finset.sum_le_sum
          intro b hb
          have hb' := (Finset.mem_filter.1 hb).2
          calc (Ab b).card ≤ ∏ i, ((Ab b).image (fun a => a i)).card := hprod b
            _ ≤ ∏ _i : ι, s := Finset.prod_le_prod (fun i _ => (hb' i).le)
            _ = s ^ Fintype.card ι := by simp
      _ = (B.filter (fun b => ∀ i, ((Ab b).image (fun a => a i)).card < s)).card *
            s ^ Fintype.card ι := by simp
      _ ≤ M * s ^ Fintype.card ι :=
          Nat.mul_le_mul_right _ (hM _ (fun b hb => hBn b (Finset.mem_filter.1 hb).1)
            (hBfree _ (Finset.filter_subset _ _)))
      _ = s ^ Fintype.card ι * M := mul_comm _ _
  · have hII : B.filter (fun b => ¬ ∀ i, ((Ab b).image (fun a => a i)).card < s) ⊆
        (Finset.univ ×ˢ Finset.range n).biUnion
          (fun p => B.filter
            (fun b => b p.1 = p.2 ∧ s ≤ ((Ab b).image (fun a => a p.1)).card)) := by
      intro b hb
      rw [Finset.mem_filter] at hb
      have hex : ∃ i, s ≤ ((Ab b).image (fun a => a i)).card := by
        by_contra hc
        exact hb.2 (fun i => not_le.1 (fun h => hc ⟨i, h⟩))
      obtain ⟨i, hi⟩ := hex
      rw [Finset.mem_biUnion]
      exact ⟨(i, b i), Finset.mem_product.2 ⟨Finset.mem_univ _,
        Finset.mem_range.2 (hBn b hb.1 i)⟩, Finset.mem_filter.2 ⟨hb.1, rfl, hi⟩⟩
    have hcell : ∀ ℓ : ι, ∀ v : ℕ,
        (B.filter (fun b => b ℓ = v ∧ s ≤ ((Ab b).image (fun a => a ℓ)).card)).card ≤ F := by
      intro ℓ v
      let ψ : (ι → ℕ) → ι → ℕ := fun a i => if i = ℓ then a ℓ % t else a i / t
      set T := (A.filter (fun a => a ℓ / t = v)).image ψ with hT
      have hTbox : ∀ a ∈ T, a ℓ < t ∧ ∀ i, i ≠ ℓ → a i < n := by
        intro x hx
        obtain ⟨a, ha, rfl⟩ := Finset.mem_image.1 hx
        have haA := (Finset.mem_filter.1 ha).1
        refine ⟨?_, fun i hi => ?_⟩
        · simp only [ψ, ite_true]
          exact Nat.mod_lt _ ht
        · simp only [ψ, hi, ite_false]
          exact Nat.div_lt_of_lt_mul (hA a haA i)
      have hTfree : ¬ HasGrid T (fun _ => k) := by
        intro h
        apply hfree
        refine (h.of_image ψ ?_).mono (Finset.filter_subset _ _)
        intro a ha a' ha' i hi
        have hv := (Finset.mem_filter.1 ha).2
        have hv' := (Finset.mem_filter.1 ha').2
        by_cases hiℓ : i = ℓ
        · subst hiℓ
          simp only [ψ, ite_true] at hi
          have e1 := Nat.div_add_mod (a i) t
          have e2 := Nat.div_add_mod (a' i) t
          rw [hv] at e1
          rw [hv'] at e2
          omega
        · simp only [ψ, hiℓ, ite_false] at hi
          exact hdiv a a' i hi
      refine le_trans ?_ (hF ℓ T hTbox hTfree)
      apply Finset.card_le_card_of_injOn (line ℓ)
      · intro b hb
        rw [Finset.mem_coe, Finset.mem_filter] at hb
        rw [Finset.mem_coe]
        apply mem_rich_of_le hs (hb.2.2.trans _)
        apply Finset.card_le_card_of_injOn (fun x => glue ℓ (line ℓ b) (x % t))
        · intro x hx
          rw [Finset.mem_coe] at hx
          obtain ⟨a, ha, rfl⟩ := Finset.mem_image.1 hx
          have hab : blk a = b := (Finset.mem_filter.1 ha).2
          have hglue : glue ℓ (line ℓ b) (a ℓ % t) = ψ a := by
            funext i
            by_cases hi : i = ℓ
            · subst hi
              simp [glue, ψ]
            · simp only [glue, hi, dite_false, line, ψ, ite_false]
              rw [← hab]
          rw [Finset.mem_coe, fiber, Finset.mem_filter]
          refine ⟨?_, line_glue ℓ _ _⟩
          change glue ℓ (line ℓ b) (a ℓ % t) ∈ T
          rw [hglue]
          refine Finset.mem_image_of_mem _ (Finset.mem_filter.2 ⟨(Finset.mem_filter.1 ha).1, ?_⟩)
          rw [← hb.2.1, ← hab]
        · intro x hx x' hx' hxx
          rw [Finset.mem_coe] at hx hx'
          obtain ⟨a, ha, rfl⟩ := Finset.mem_image.1 hx
          obtain ⟨a', ha', rfl⟩ := Finset.mem_image.1 hx'
          have hab : a ℓ / t = b ℓ := congrFun (Finset.mem_filter.1 ha).2 ℓ
          have hab' : a' ℓ / t = b ℓ := congrFun (Finset.mem_filter.1 ha').2 ℓ
          have hm := congrFun hxx ℓ
          simp only [glue, dite_true] at hm
          have e1 := Nat.div_add_mod (a ℓ) t
          have e2 := Nat.div_add_mod (a' ℓ) t
          rw [hab] at e1
          rw [hab'] at e2
          omega
      · intro b hb b' hb' hbb
        rw [Finset.mem_coe, Finset.mem_filter] at hb hb'
        exact eq_of_line_eq hbb (hb.2.1.trans hb'.2.1.symm)
    calc ∑ b ∈ B.filter (fun b => ¬ ∀ i, ((Ab b).image (fun a => a i)).card < s), (Ab b).card
        ≤ ∑ b ∈ B.filter (fun b => ¬ ∀ i, ((Ab b).image (fun a => a i)).card < s),
            t ^ Fintype.card ι := by
          apply Finset.sum_le_sum
          intro b _
          calc (Ab b).card ≤ ∏ i, ((Ab b).image (fun a => a i)).card := hprod b
            _ ≤ ∏ _i : ι, t := Finset.prod_le_prod (fun i _ => himg b i)
            _ = t ^ Fintype.card ι := by simp
      _ = (B.filter (fun b => ¬ ∀ i, ((Ab b).image (fun a => a i)).card < s)).card *
            t ^ Fintype.card ι := by simp
      _ ≤ (Fintype.card ι * n * F) * t ^ Fintype.card ι := by
          apply Nat.mul_le_mul_right
          refine (Finset.card_le_card hII).trans (Finset.card_biUnion_le.trans ?_)
          calc ∑ p ∈ Finset.univ ×ˢ Finset.range n,
                (B.filter (fun b => b p.1 = p.2 ∧ s ≤ ((Ab b).image (fun a => a p.1)).card)).card
              ≤ ∑ _p ∈ Finset.univ ×ˢ Finset.range n, F :=
                Finset.sum_le_sum (fun p _ => hcell p.1 p.2)
            _ = Fintype.card ι * n * F := by simp [Finset.card_product]
      _ = t ^ Fintype.card ι * (Fintype.card ι * n * F) := mul_comm _ _

omit [DecidableEq ι] in
private theorem card_le_pow_of_box {n : ℕ} {A : Finset (ι → ℕ)} (hA : ∀ a ∈ A, ∀ i, a i < n) :
    A.card ≤ n ^ Fintype.card ι := by
  classical
  calc A.card ≤ (Fintype.piFinset (fun _ : ι => Finset.range n)).card :=
        Finset.card_le_card (fun a ha =>
          Fintype.mem_piFinset.2 (fun i => Finset.mem_range.2 (hA a ha i)))
    _ = n ^ Fintype.card ι := by simp

omit [DecidableEq ι] in
/-- In dimension one, a set avoiding the grid of side `k` has fewer than `2 ^ k` points. -/
private theorem card_le_of_card_eq_one (hι : Fintype.card ι = 1) {k n : ℕ} {A : Finset (ι → ℕ)}
    (hA : ∀ a ∈ A, ∀ i, a i < n) (hfree : ¬ HasGrid A (fun _ => k)) : A.card ≤ 2 ^ k := by
  classical
  obtain ⟨ℓ, hℓ⟩ := Fintype.card_eq_one_iff.1 hι
  have : Nonempty ι := ⟨ℓ⟩
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · exact absurd (hasGrid_zero A) hfree
  have : IsEmpty {i // i ≠ ℓ} := ⟨fun i => i.2 (hℓ i)⟩
  have hM : ∀ B : Finset ({i // i ≠ ℓ} → ℕ), (∀ b ∈ B, ∀ i, b i < n) →
      ¬ HasGrid B (fun i => (fun _ : ι => k) i) → B.card ≤ 0 := by
    intro B _ hB
    rw [eq_empty_of_not_hasGrid hB, Finset.card_empty]
  have hupd : Function.update (fun _ : ι => k) ℓ k = fun _ => k := Function.update_eq_self ℓ _
  have hb := rich_bound ℓ (κ := fun _ : ι => k) hM k hk (k - 1) n le_rfl A
    (fun a ha => ⟨(hA a ha ℓ).trans
      (Nat.lt_two_pow_self.trans_le (Nat.pow_le_pow_right (by norm_num) (by omega))),
      fun i hi => absurd (hℓ i) hi⟩)
    (by rw [hupd]; exact hfree)
  rw [mul_zero] at hb
  have hzero : (rich ℓ A (2 ^ (k - 1))).card = 0 := by
    rcases Nat.eq_zero_or_pos (rich ℓ A (2 ^ (k - 1))).card with h | h
    · exact h
    · have := Nat.mul_pos h (Nat.two_pow_pos (k - 1))
      omega
  by_contra hlt
  have hlt' : 2 ^ (k - 1) ≤ A.card := by
    have : 2 ^ (k - 1) ≤ 2 ^ k := Nat.pow_le_pow_right (by norm_num) (by omega)
    omega
  obtain ⟨a, ha⟩ := Finset.card_pos.1 (lt_of_lt_of_le Nat.one_le_two_pow hlt')
  have hfib : fiber ℓ A (line ℓ a) = A :=
    Finset.filter_true_of_mem (fun a' _ => funext (fun x => absurd (hℓ x) x.2))
  have hmem : line ℓ a ∈ rich ℓ A (2 ^ (k - 1)) :=
    mem_rich_of_le Nat.one_le_two_pow (by rw [hfib]; exact hlt')
  rw [Finset.card_eq_zero] at hzero
  rw [hzero] at hmem
  exact Finset.notMem_empty _ hmem

/-- The Geneson–Tian bound: a subset of `[0, n)^D` avoiding the grid of side `k` has at most
`α * 2 ^ (b * k) * n ^ (D - 1)` points. -/
private theorem discrete_bound (D : ℕ) : ∃ α b : ℕ, ∀ (ν : Type) [Fintype ν] [DecidableEq ν],
    Fintype.card ν = D → ∀ k n : ℕ, ∀ A : Finset (ν → ℕ), (∀ a ∈ A, ∀ i, a i < n) →
      ¬ HasGrid A (fun _ => k) → A.card ≤ α * 2 ^ (b * k) * n ^ (D - 1) := by
  induction D with
  | zero =>
    refine ⟨0, 0, fun ν _ _ hν k n A _ hfree => ?_⟩
    have : IsEmpty ν := Fintype.card_eq_zero_iff.1 hν
    rw [eq_empty_of_not_hasGrid hfree]
    simp
  | succ d ih =>
    rcases Nat.eq_zero_or_pos d with rfl | hd
    · refine ⟨1, 1, fun ν _ _ hν k n A hA hfree => ?_⟩
      simpa using card_le_of_card_eq_one hν hA hfree
    obtain ⟨α, b, hαb⟩ := ih
    refine ⟨1 + 2 * (d + 1) * α, b + (d + 1) * (d + 3), fun ν _ _ hν k => ?_⟩
    have : Nonempty ν := Fintype.card_pos_iff.1 (by omega)
    rcases Nat.eq_zero_or_pos k with rfl | hk
    · intro n A _ hfree
      exact absurd (hasGrid_zero A) hfree
    set Λ := (1 + 2 * (d + 1) * α) * 2 ^ ((b + (d + 1) * (d + 3)) * k) with hΛ
    set t := 2 ^ (k * (d + 1)) with ht
    set s := 2 ^ (k - 1) with hs
    have htpos : 0 < t := by positivity
    have ht2 : 2 ≤ t := by
      rw [ht]
      calc 2 = 2 ^ 1 := by norm_num
        _ ≤ 2 ^ (k * (d + 1)) := Nat.pow_le_pow_right (by norm_num) (by nlinarith)
    have hpowb : 2 ^ ((b + (d + 1) * (d + 3)) * k) = 2 ^ (b * k) * t ^ (d + 3) := by
      rw [ht, ← pow_mul, ← pow_add]
      congr 1
      ring
    have htΛ : t ≤ Λ := by
      have h1 : t ≤ t ^ (d + 3) := Nat.le_self_pow (by omega) t
      have h2 : 1 ≤ 2 ^ (b * k) := Nat.one_le_two_pow
      rw [hΛ, hpowb]
      calc t ≤ t ^ (d + 3) := h1
        _ ≤ 2 ^ (b * k) * t ^ (d + 3) := Nat.le_mul_of_pos_left _ (by positivity)
        _ ≤ (1 + 2 * (d + 1) * α) * (2 ^ (b * k) * t ^ (d + 3)) :=
            Nat.le_mul_of_pos_left _ (by omega)
    have h2Λ : 2 * ((d + 1) * t ^ (d + 3) * (α * 2 ^ (b * k))) ≤ Λ := by
      rw [hΛ, hpowb]
      nlinarith [Nat.zero_le (2 ^ (b * k) * t ^ (d + 3))]
    have hrich : ∀ n' : ℕ, ∀ ℓ : ν, ∀ T : Finset (ν → ℕ),
        (∀ a ∈ T, a ℓ < t ∧ ∀ i, i ≠ ℓ → a i < n') → ¬ HasGrid T (fun _ => k) →
        (rich ℓ T s).card ≤ t ^ 2 * (α * 2 ^ (b * k) * n' ^ (d - 1)) := by
      intro n' ℓ T hT hTfree
      have hcard : Fintype.card {i // i ≠ ℓ} = d := by
        rw [Fintype.card_subtype, Finset.filter_ne', Finset.card_erase_of_mem (Finset.mem_univ _),
          Finset.card_univ, hν]
        rfl
      have hM : ∀ B : Finset ({i // i ≠ ℓ} → ℕ), (∀ b ∈ B, ∀ i, b i < n') →
          ¬ HasGrid B (fun i => (fun _ : ν => k) i) → B.card ≤ α * 2 ^ (b * k) * n' ^ (d - 1) :=
        fun B hB hBfree => hαb {i // i ≠ ℓ} hcard k n' B hB hBfree
      have he : k - 1 + (k * (d + 1) - (k - 1)) = k * (d + 1) := by
        have : k - 1 ≤ k * (d + 1) :=
          le_trans (Nat.sub_le _ _) (Nat.le_mul_of_pos_right _ (by omega))
        omega
      have hupd : Function.update (fun _ : ν => k) ℓ k = fun _ => k :=
        Function.update_eq_self ℓ _
      have hb := rich_bound ℓ (κ := fun _ : ν => k) hM k hk (k - 1) (k * (d + 1) - (k - 1))
        le_rfl T (fun a ha => ⟨by rw [he]; exact (hT a ha).1, (hT a ha).2⟩)
        (by rw [hupd]; exact hTfree)
      have h' : s * (rich ℓ T s).card ≤ s * (t ^ 2 * (α * 2 ^ (b * k) * n' ^ (d - 1))) := by
        calc s * (rich ℓ T s).card = (rich ℓ T s).card * 2 ^ (k - 1) := mul_comm _ _
          _ ≤ 2 ^ (k - 1) * (2 ^ (k - 1 + (k * (d + 1) - (k - 1)))) ^ 2 *
                (α * 2 ^ (b * k) * n' ^ (d - 1)) := hb
          _ = s * (t ^ 2 * (α * 2 ^ (b * k) * n' ^ (d - 1))) := by
              rw [he]
              ring
      exact Nat.le_of_mul_le_mul_left h' (by positivity)
    intro n
    induction n using Nat.strong_induction_on with
    | _ n ihn =>
    intro A hA hfree
    rw [Nat.add_sub_cancel]
    by_cases hnt : n ≤ t
    · calc A.card ≤ n ^ (d + 1) := by
            rw [← hν]
            exact card_le_pow_of_box hA
        _ = n * n ^ d := by ring
        _ ≤ t * n ^ d := Nat.mul_le_mul_right _ hnt
        _ ≤ Λ * n ^ d := Nat.mul_le_mul_right _ htΛ
    · have htn : t < n := not_le.1 hnt
      set n' := (n + t - 1) / t with hn'
      have e1 : n + t - 1 < n' * t + t := Nat.lt_div_mul_add htpos
      have e2 : n' * t ≤ n + t - 1 := Nat.div_mul_le_self _ _
      rw [mul_comm] at e1 e2
      have h1 : n ≤ t * n' := by omega
      have h2 : t * n' ≤ 2 * n := by omega
      have h3 : n' < n := by
        rw [hn', Nat.div_lt_iff_lt_mul htpos]
        have := Nat.mul_le_mul_left n ht2
        omega
      have hd1 : n' * n' ^ (d - 1) = n' ^ d := by
        rw [← pow_succ']
        congr 1
        omega
      have hA' : ∀ a ∈ A, ∀ i, a i < t * n' := fun a ha i => (hA a ha i).trans_le h1
      have hIH : ∀ B : Finset (ν → ℕ), (∀ b ∈ B, ∀ i, b i < n') → ¬ HasGrid B (fun _ => k) →
          B.card ≤ Λ * n' ^ d := fun B hB hBf => by
        have := ihn n' h3 B hB hBf
        rwa [Nat.add_sub_cancel] at this
      have hblk := card_le_blocks (s := s) htpos Nat.one_le_two_pow hIH (hrich n') A hA' hfree
      rw [hν] at hblk
      have hX : n' ^ d ≤ n ^ d := Nat.pow_le_pow_left h3.le d
      have hT2 : t ^ (d + 1) * ((d + 1) * n' * (t ^ 2 * (α * 2 ^ (b * k) * n' ^ (d - 1)))) =
          (d + 1) * t ^ (d + 3) * (α * 2 ^ (b * k)) * n' ^ d := by
        rw [← hd1]
        ring
      have hst : 2 * 2 ^ d * s ^ (d + 1) = t := by
        rw [hs, ht, ← pow_mul, ← pow_succ', ← pow_add]
        congr 1
        obtain ⟨k', rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
        simp only [Nat.add_sub_cancel]
        ring
      have hT1 : 2 * s ^ (d + 1) * n' ^ d ≤ n ^ d := by
        have hpos : 0 < t ^ d := by positivity
        refine Nat.le_of_mul_le_mul_left ?_ hpos
        calc t ^ d * (2 * s ^ (d + 1) * n' ^ d) = 2 * s ^ (d + 1) * (t * n') ^ d := by ring
          _ ≤ 2 * s ^ (d + 1) * (2 * n) ^ d :=
              Nat.mul_le_mul_left _ (Nat.pow_le_pow_left h2 d)
          _ = (2 * 2 ^ d * s ^ (d + 1)) * n ^ d := by ring
          _ = t * n ^ d := by rw [hst]
          _ ≤ t ^ d * n ^ d := Nat.mul_le_mul_right _ (Nat.le_self_pow (by omega) t)
      have key : 2 * A.card ≤ 2 * (Λ * n ^ d) := by
        calc 2 * A.card ≤ 2 * (s ^ (d + 1) * (Λ * n' ^ d)) +
              2 * ((d + 1) * t ^ (d + 3) * (α * 2 ^ (b * k)) * n' ^ d) := by
              rw [← hT2]
              omega
          _ = Λ * (2 * s ^ (d + 1) * n' ^ d) +
              2 * ((d + 1) * t ^ (d + 3) * (α * 2 ^ (b * k))) * n' ^ d := by ring
          _ ≤ Λ * n ^ d + Λ * n ^ d :=
              Nat.add_le_add (Nat.mul_le_mul_left _ hT1) (Nat.mul_le_mul h2Λ hX)
          _ = 2 * (Λ * n ^ d) := by ring
      omega

/-- The rank of `p` among the `i`-th coordinates of the points of `P`. -/
private noncomputable def rk {d : ℕ} (P : Finset (Fin d → ℝ)) (i : Fin d) (p : Fin d → ℝ) : ℕ :=
  (P.filter (fun q => q i < p i)).card

private theorem rk_lt_card {d : ℕ} {P : Finset (Fin d → ℝ)} {i : Fin d} {p : Fin d → ℝ}
    (hp : p ∈ P) : rk P i p < P.card :=
  Finset.card_lt_card (Finset.filter_ssubset.2 ⟨p, hp, lt_irrefl _⟩)

private theorem rk_lt_rk {d : ℕ} {P : Finset (Fin d → ℝ)} {i : Fin d} {p q : Fin d → ℝ}
    (hq : q ∈ P) (hqp : q i < p i) : rk P i q < rk P i p := by
  apply Finset.card_lt_card
  rw [Finset.ssubset_iff_of_subset]
  · exact ⟨q, Finset.mem_filter.2 ⟨hq, hqp⟩, fun h => lt_irrefl _ (Finset.mem_filter.1 h).2⟩
  · intro r hr
    rw [Finset.mem_filter] at hr ⊢
    exact ⟨hr.1, hr.2.trans hqp⟩

/-- Coordinate gaps are bounded by `c` times rank differences when consecutive gaps are at most
`c`. -/
private theorem sub_le_mul_rk {d : ℕ} {P : Finset (Fin d → ℝ)} {c : ℝ} (i : Fin d)
    (hgap : ∀ p ∈ P, ∀ q ∈ P, p i < q i → (∀ r ∈ P, ¬ (p i < r i ∧ r i < q i)) → q i - p i ≤ c) :
    ∀ N, ∀ p ∈ P, ∀ q ∈ P, p i < q i →
      (P.filter (fun r => p i < r i ∧ r i < q i)).card ≤ N →
      q i - p i ≤ c * ((rk P i q : ℝ) - rk P i p) := by
  have base : ∀ p ∈ P, ∀ q ∈ P, p i < q i → (∀ r ∈ P, ¬ (p i < r i ∧ r i < q i)) →
      q i - p i ≤ c * ((rk P i q : ℝ) - rk P i p) := by
    intro p hp q hq hpq hnone
    have h1 := hgap p hp q hq hpq hnone
    have h2 : rk P i p < rk P i q := rk_lt_rk hp hpq
    have h3 : (rk P i p : ℝ) + 1 ≤ rk P i q := by exact_mod_cast h2
    have hc : 0 ≤ c := (sub_pos.2 hpq).le.trans h1
    nlinarith
  intro N
  induction N with
  | zero =>
    intro p hp q hq hpq hN
    refine base p hp q hq hpq (fun r hr hr' => ?_)
    have : 0 < (P.filter (fun r => p i < r i ∧ r i < q i)).card :=
      Finset.card_pos.2 ⟨r, Finset.mem_filter.2 ⟨hr, hr'⟩⟩
    omega
  | succ N ih =>
    intro p hp q hq hpq hN
    by_cases hnone : ∀ r ∈ P, ¬ (p i < r i ∧ r i < q i)
    · exact base p hp q hq hpq hnone
    obtain ⟨r, hr, hr'⟩ : ∃ r ∈ P, p i < r i ∧ r i < q i := by
      by_contra h
      exact hnone (fun r hr h' => h ⟨r, hr, h'⟩)
    have hA : (P.filter (fun x => p i < x i ∧ x i < r i)).card ≤ N := by
      have : (P.filter (fun x => p i < x i ∧ x i < r i)) ⊂
          (P.filter (fun x => p i < x i ∧ x i < q i)) := by
        rw [Finset.ssubset_iff_of_subset]
        · exact ⟨r, Finset.mem_filter.2 ⟨hr, hr'⟩,
            fun h => lt_irrefl _ (Finset.mem_filter.1 h).2.2⟩
        · intro x hx
          rw [Finset.mem_filter] at hx ⊢
          exact ⟨hx.1, hx.2.1, hx.2.2.trans hr'.2⟩
      have := Finset.card_lt_card this
      omega
    have hB : (P.filter (fun x => r i < x i ∧ x i < q i)).card ≤ N := by
      have : (P.filter (fun x => r i < x i ∧ x i < q i)) ⊂
          (P.filter (fun x => p i < x i ∧ x i < q i)) := by
        rw [Finset.ssubset_iff_of_subset]
        · exact ⟨r, Finset.mem_filter.2 ⟨hr, hr'⟩,
            fun h => lt_irrefl _ (Finset.mem_filter.1 h).2.1⟩
        · intro x hx
          rw [Finset.mem_filter] at hx ⊢
          exact ⟨hx.1, hr'.1.trans hx.2.1, hx.2.2⟩
      have := Finset.card_lt_card this
      omega
    have e1 := ih p hp r hr hr'.1 hA
    have e2 := ih r hr q hq hr'.2 hB
    linarith

omit [DecidableEq ι] [Fintype ι] in
/-- Grid points spread out by at least the difference of their grid indices. -/
private theorem grid_chain {κ : ι → ℕ} {g : (ι → ℕ) → ι → ℕ}
    (hlt : ∀ j j', (∀ i, j i < κ i) → (∀ i, j' i < κ i) → ∀ i, j i < j' i → g j i < g j' i)
    (i : ι) : ∀ m, ∀ j j' : ι → ℕ, (∀ i, j i < κ i) → (∀ i, j' i < κ i) → j i + m < j' i →
      g j i + m < g j' i := by
  classical
  intro m
  induction m with
  | zero =>
    intro j j' hj hj' h
    simpa using hlt j j' hj hj' i (by simpa using h)
  | succ m ih =>
    intro j j' hj hj' h
    have hj'' : ∀ x, Function.update j' i (j' i - 1) x < κ x := by
      intro x
      by_cases hx : x = i
      · subst hx
        have := hj' x
        simp only [Function.update_self]
        omega
      · rw [Function.update_of_ne hx]
        exact hj' x
    have h1 := ih j _ hj hj'' (by rw [Function.update_self]; omega)
    have h2 := hlt _ _ hj'' hj' i (by rw [Function.update_self]; omega)
    omega

/-- A grid of lattice points of a translated `c`-lattice inside `S` yields a copy of `P`. -/
private theorem containsPatternD_of_hasGrid {d : ℕ} {P : Finset (Fin d → ℝ)} {c : ℝ}
    (hc : 0 < c) (hinj : ∀ i, Set.InjOn (fun p : Fin d → ℝ => p i) (P : Set (Fin d → ℝ)))
    (hgap : ∀ i, ∀ p ∈ P, ∀ q ∈ P, p i < q i → (∀ r ∈ P, ¬ (p i < r i ∧ r i < q i)) →
      q i - p i ≤ c)
    {S : Set (Fin d → ℝ)} {u : Fin d → ℝ} {A : Finset (Fin d → ℕ)}
    (hA : ∀ z ∈ A, (fun i => u i + c * z i) ∈ S) (h : HasGrid A (fun _ => P.card)) :
    ContainsPatternD S (P : Set (Fin d → ℝ)) := by
  classical
  obtain ⟨g, hg, hlt⟩ := h
  let rv : (Fin d → ℝ) → Fin d → ℕ := fun p i => rk P i p
  have hrv : ∀ p ∈ P, ∀ i, rv p i < P.card := fun p hp i => rk_lt_card hp
  let pt : Fin d → ℝ → Fin d → ℝ := fun i y => if h : ∃ p ∈ P, p i = y then h.choose else 0
  have hpt : ∀ i, ∀ p ∈ P, pt i (p i) = p := by
    intro i p hp
    have h : ∃ q ∈ P, q i = p i := ⟨p, hp, rfl⟩
    simp only [pt, dite_eq_left h]
    exact hinj i h.choose_spec.1 hp h.choose_spec.2
  refine ⟨fun i y => u i + c * (g (rv (pt i y)) i : ℝ), ?_, ?_⟩
  · intro i p hp q hq hqp
    simp only [hpt i p hp, hpt i q hq]
    have hr := rk_lt_rk (i := i) hq hqp
    have hchain := grid_chain hlt i (rk P i p - rk P i q - 1) (rv q) (rv p) (hrv q hq)
      (hrv p hp) (by simp only [rv]; omega)
    have hgap' := sub_le_mul_rk i (hgap i) _ q hq p hp hqp le_rfl
    have hnat : g (rv q) i + rk P i p ≤ g (rv p) i + rk P i q := by omega
    have hreal : ((g (rv q) i : ℕ) : ℝ) + rk P i p ≤ g (rv p) i + rk P i q := by
      exact_mod_cast hnat
    have hmul := mul_le_mul_of_nonneg_left
      (show (rk P i p : ℝ) - rk P i q ≤ (g (rv p) i : ℝ) - g (rv q) i by linarith) hc.le
    linarith
  · intro p hp
    have := hA _ (hg _ (hrv p hp))
    simpa [fun i => hpt i p hp] using this

open Classical MeasureTheory in
/-- Averaging over translates of a `c`-lattice: the volume of `S` is at most `c ^ d` times a
uniform bound on the number of lattice points of each translate lying in `S`. -/
private theorem volume_le_grid {d : ℕ} {S : Set (Fin d → ℝ)} (hS : IsOpen S) {n c : ℝ}
    (hc : 0 < c) (hSn : S ⊆ Set.Icc 0 (fun _ => n)) {B : ℕ}
    (hB : ∀ u : Fin d → ℝ, ((Fintype.piFinset (fun _ : Fin d => Finset.range (⌊n / c⌋₊ + 1))).filter
      (fun z : Fin d → ℕ => (fun i => u i + c * z i) ∈ S)).card ≤ B) :
    volume S ≤ B * ENNReal.ofReal (c ^ d) := by
  classical
  set Z := Fintype.piFinset (fun _ : Fin d => Finset.range (⌊n / c⌋₊ + 1)) with hZ
  set Q : Set (Fin d → ℝ) :=
    Set.pi Set.univ (fun i => Set.Ico ((0 : Fin d → ℝ) i) ((fun _ => c) i)) with hQ
  let v : (Fin d → ℕ) → Fin d → ℝ := fun z i => c * z i
  let E : (Fin d → ℕ) → Set (Fin d → ℝ) := fun z => {u | (fun i => u i + c * z i) ∈ S}
  have hEm : ∀ z, MeasurableSet (E z) := fun z =>
    (hS.preimage (continuous_pi (fun i => (continuous_apply i).add continuous_const))).measurableSet
  have hcover : S ⊆ ⋃ z ∈ Z, S ∩ ((fun x => x - v z) ⁻¹' Q) := by
    intro x hx
    have hx0 := hSn hx
    refine Set.mem_biUnion (x := fun i => ⌊x i / c⌋₊) ?_ ⟨hx, ?_⟩
    · rw [Finset.mem_coe, hZ, Fintype.mem_piFinset]
      intro i
      exact Finset.mem_range.2 (Nat.lt_succ_of_le
        (Nat.floor_le_floor (div_le_div_of_nonneg_right (hx0.2 i) hc.le)))
    · simp only [Set.mem_preimage, hQ, Set.mem_pi, Set.mem_univ, true_implies, Set.mem_Ico]
      intro i
      have h0 : 0 ≤ x i / c := div_nonneg (hx0.1 i) hc.le
      have hf1 := Nat.floor_le h0
      have hf2 := Nat.lt_floor_add_one (x i / c)
      rw [le_div_iff₀ hc] at hf1
      rw [div_lt_iff₀ hc] at hf2
      simp only [Pi.sub_apply, Pi.zero_apply, v]
      constructor <;> nlinarith
  calc volume S ≤ volume (⋃ z ∈ Z, S ∩ ((fun x => x - v z) ⁻¹' Q)) := measure_mono hcover
    _ ≤ ∑ z ∈ Z, volume (S ∩ ((fun x => x - v z) ⁻¹' Q)) := measure_biUnion_finset_le _ _
    _ = ∑ z ∈ Z, volume (E z ∩ Q) := by
        refine Finset.sum_congr rfl (fun z _ => ?_)
        rw [← measure_preimage_add_right volume (v z)]
        congr 1
        ext u
        simp only [Set.mem_preimage, Set.mem_inter_iff, add_sub_cancel_right, E, Set.mem_ofPred_eq]
        rfl
    _ = ∑ z ∈ Z, ∫⁻ u in Q, (E z).indicator 1 u := by
        refine Finset.sum_congr rfl (fun z _ => ?_)
        rw [lintegral_indicator_one (hEm z), Measure.restrict_apply (hEm z)]
    _ = ∫⁻ u in Q, ∑ z ∈ Z, (E z).indicator 1 u :=
        (lintegral_finsetSum _ (fun z _ => measurable_one.indicator (hEm z))).symm
    _ ≤ ∫⁻ _ in Q, (B : ENNReal) := by
        apply lintegral_mono
        intro u
        calc ∑ z ∈ Z, (E z).indicator 1 u
            = ((Z.filter (fun z : Fin d → ℕ => (fun i => u i + c * z i) ∈ S)).card : ENNReal) := by
              simp only [Set.indicator_apply, Pi.one_apply, E, Set.mem_ofPred_eq]
              rw [Finset.sum_boole]
          _ ≤ B := by exact_mod_cast hB u
    _ = B * ENNReal.ofReal (c ^ d) := by
        rw [setLIntegral_const, hQ, Real.volume_pi_Ico]
        simp [ENNReal.ofReal_pow hc.le]

end Helpers

/-- **Upper bound for higher-dimensional permutation-type patterns.** For every $d$ there is a
real number $C$ such that for every real $c > 0$ there is a real number $K$ with the following
property. Let $P \subseteq \mathbb{R}^d$ be a finite set of $k$ points such that, for each
coordinate $i$, distinct points of $P$ have distinct $i$-th coordinates and consecutive values of
the $i$-th coordinate on $P$ differ by at most $c$. Then
$\mathrm{opx}(n, P, d) \le K \cdot 2^{Ck} \cdot n^{d-1}$ for every natural number $n$, where
$n^{d-1}$ means $1$ when $d = 0$.

Source: Jesse Geneson, *Continuous Turán Numbers*, INTEGERS 24 (2024), Article A1, Corollary 5.12
(`integers-2024-A1-cor-5-12`). -/
public theorem opxD_permutation_pattern_le (d : ℕ) :
    ∃ C : ℝ, ∀ c : ℝ, 0 < c → ∃ K : ℝ, ∀ P : Finset (Fin d → ℝ),
      (∀ i, Set.InjOn (fun p : Fin d → ℝ => p i) (P : Set (Fin d → ℝ))) →
      (∀ i, ∀ p ∈ P, ∀ q ∈ P, p i < q i → (∀ r ∈ P, ¬ (p i < r i ∧ r i < q i)) →
        q i - p i ≤ c) →
      ∀ n : ℕ, opxD d n P ≤ K * (2 : ℝ) ^ (C * P.card) * (n : ℝ) ^ (d - 1)
    := by
  classical
  obtain ⟨α, b, hαb⟩ := discrete_bound d
  refine ⟨b, fun c hc => ⟨c ^ d * α * (1 / c + 1) ^ (d - 1) + 1, fun P hinj hgap n => ?_⟩⟩
  have h2 : (2 : ℝ) ^ ((b : ℝ) * (P.card : ℝ)) = ((2 ^ (b * P.card) : ℕ) : ℝ) := by
    rw [show (b : ℝ) * (P.card : ℝ) = ((b * P.card : ℕ) : ℝ) by push_cast; ring,
      Real.rpow_natCast]
    push_cast
    ring
  rw [h2]
  have hRHS0 : 0 ≤ (c ^ d * α * (1 / c + 1) ^ (d - 1) + 1) * ((2 ^ (b * P.card) : ℕ) : ℝ) *
      (n : ℝ) ^ (d - 1) := by positivity
  apply (opxD_le_iff hRHS0).2
  intro S hS hSn hfree
  by_cases hn0 : n = 0 ∧ 1 ≤ d
  · have hzero : MeasureTheory.volume S = 0 := by
      refine nonpos_iff_eq_zero.1 ?_
      calc MeasureTheory.volume S
          ≤ MeasureTheory.volume (Set.Icc (0 : Fin d → ℝ) (fun _ => (n : ℝ))) :=
            MeasureTheory.measure_mono hSn
        _ = 0 := by
            rw [Real.volume_Icc_pi]
            exact Finset.prod_eq_zero (i := ⟨0, hn0.2⟩) (Finset.mem_univ _) (by simp [hn0.1])
    rw [MeasureTheory.measureReal_def, hzero, ENNReal.toReal_zero]
    exact hRHS0
  · set N := ⌊(n : ℝ) / c⌋₊ + 1 with hNdef
    have hgrid : ∀ u : Fin d → ℝ, ((Fintype.piFinset (fun _ : Fin d => Finset.range N)).filter
        (fun z : Fin d → ℕ => (fun i => u i + c * z i) ∈ S)).card ≤
          α * 2 ^ (b * P.card) * N ^ (d - 1) := by
      intro u
      apply hαb (Fin d) (Fintype.card_fin d) P.card N
      · intro z hz i
        exact Finset.mem_range.1 (Fintype.mem_piFinset.1 (Finset.mem_filter.1 hz).1 i)
      · intro h
        exact hfree (containsPatternD_of_hasGrid hc hinj hgap
          (fun z hz => (Finset.mem_filter.1 hz).2) h)
    have hvol := volume_le_grid hS hc hSn hgrid
    have hreal : MeasureTheory.volume.real S ≤
        ((α * 2 ^ (b * P.card) * N ^ (d - 1) : ℕ) : ℝ) * c ^ d := by
      rw [MeasureTheory.measureReal_def]
      calc (MeasureTheory.volume S).toReal
          ≤ (((α * 2 ^ (b * P.card) * N ^ (d - 1) : ℕ) : ENNReal) *
              ENNReal.ofReal (c ^ d)).toReal :=
            ENNReal.toReal_mono (ENNReal.mul_ne_top (ENNReal.natCast_ne_top _)
              ENNReal.ofReal_ne_top) hvol
        _ = ((α * 2 ^ (b * P.card) * N ^ (d - 1) : ℕ) : ℝ) * c ^ d := by
            rw [ENNReal.toReal_mul, ENNReal.toReal_natCast, ENNReal.toReal_ofReal (by positivity)]
    have hN : (N : ℝ) ^ (d - 1) ≤ (1 / c + 1) ^ (d - 1) * (n : ℝ) ^ (d - 1) := by
      by_cases hd1 : d - 1 = 0
      · simp [hd1]
      · have hn1 : 1 ≤ n := by
          by_contra h
          exact hn0 ⟨by omega, by omega⟩
        rw [← mul_pow]
        apply pow_le_pow_left₀ (by positivity)
        have hfl := Nat.floor_le (div_nonneg (Nat.cast_nonneg (α := ℝ) n) hc.le)
        have hn1' : (1 : ℝ) ≤ n := by exact_mod_cast hn1
        have hNle : (N : ℝ) ≤ n / c + 1 := by
          rw [hNdef]
          push_cast
          linarith
        calc (N : ℝ) ≤ n / c + 1 := hNle
          _ ≤ (1 / c + 1) * n := by
              rw [add_mul, one_mul, one_div, inv_mul_eq_div]
              linarith
    calc MeasureTheory.volume.real S
        ≤ ((α * 2 ^ (b * P.card) * N ^ (d - 1) : ℕ) : ℝ) * c ^ d := hreal
      _ = c ^ d * α * ((2 ^ (b * P.card) : ℕ) : ℝ) * (N : ℝ) ^ (d - 1) := by
          push_cast
          ring
      _ ≤ c ^ d * α * ((2 ^ (b * P.card) : ℕ) : ℝ) *
            ((1 / c + 1) ^ (d - 1) * (n : ℝ) ^ (d - 1)) := by
          gcongr
      _ = c ^ d * α * (1 / c + 1) ^ (d - 1) *
            (((2 ^ (b * P.card) : ℕ) : ℝ) * (n : ℝ) ^ (d - 1)) := by
          ring
      _ ≤ (c ^ d * α * (1 / c + 1) ^ (d - 1) + 1) *
            (((2 ^ (b * P.card) : ℕ) : ℝ) * (n : ℝ) ^ (d - 1)) :=
          mul_le_mul_of_nonneg_right (by linarith) (by positivity)
      _ = (c ^ d * α * (1 / c + 1) ^ (d - 1) + 1) * ((2 ^ (b * P.card) : ℕ) : ℝ) *
            (n : ℝ) ^ (d - 1) := by ring

end

end MetaMathlibExt
