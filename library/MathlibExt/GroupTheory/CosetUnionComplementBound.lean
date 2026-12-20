/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.Group.Subgroup.Basic
public import Mathlib.SetTheory.Cardinal.Finite
import Mathlib.GroupTheory.Coset.Card
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.FiniteDimensional.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.Field.Rat

/-!
# Complements of finite unions of group cosets

Encode coset membership by equality of two coset labels. A product of `n` label differences
is nonzero precisely on a translate of the complement. Expanding the product gives only `2 ^ n`
squarefree monomials, so a spanning subfamily of at most that many translates still covers.
-/

@[expose] public section

namespace MathlibExt.GroupTheory.CosetUnionComplementBoundWanted

/-- `C` is a left coset or a right coset of some subgroup of `G`. -/
def IsLeftOrRightCoset {G : Type} [Group G] (C : Set G) : Prop :=
  ∃ (H : Subgroup G) (g : G),
    C = { x : G | g⁻¹ * x ∈ H } ∨ C = { x : G | x * g⁻¹ ∈ H }

/-- If `n` left-or-right cosets do not cover a finite group, their complement has size at least
the group order divided by `2 ^ n`. -/
def conjecture : Prop :=
  ∀ (G : Type) [Group G] [Finite G] (n : ℕ) (C : Fin n → Set G),
    (∀ i, IsLeftOrRightCoset (C i)) →
      (∃ x : G, ∀ i, x ∉ C i) →
        Nat.card G ≤ 2 ^ n * Nat.card { x : G // ∀ i, x ∉ C i }

-- For a left coset `gH` compare `rgH` with `yH`; for a right coset `Hg`
-- compare `rH` with `(yg⁻¹)H`. No normality assumption is needed.
private lemma coset_labels {G : Type} [Group G] [Finite G] {C : Set G}
    (hC : IsLeftOrRightCoset C) : ∃ u v : G → ℚ, ∀ r y, u r = v y ↔ r⁻¹ * y ∈ C := by
  classical
  obtain ⟨H, g, hg⟩ := hC
  let : Fintype (G ⧸ H) := Fintype.ofFinite _
  let e := Fintype.equivFin (G ⧸ H)
  let label (q : G ⧸ H) : ℚ := (e q).val
  have hinj : Function.Injective label := by
    intro x y hxy
    apply e.injective
    apply Fin.ext
    change ((e x).val : ℚ) = ((e y).val : ℚ) at hxy
    exact_mod_cast hxy
  rcases hg with rfl | rfl
  · refine ⟨fun r => label ((r * g : G) : G ⧸ H), fun y => label (y : G ⧸ H), ?_⟩
    intro r y
    rw [hinj.eq_iff, QuotientGroup.eq]
    simp [mul_assoc]
  · refine ⟨fun r => label (r : G ⧸ H), fun y => label ((y * g⁻¹ : G) : G ⧸ H), ?_⟩
    intro r y
    rw [hinj.eq_iff, QuotientGroup.eq]
    simp [mul_assoc]

private def monomials {n : ℕ} (u : Fin n → ℚ) (s : Finset (Fin n)) : ℚ := ∏ i ∈ s, u i

private noncomputable def evaluation {n : ℕ} (v : Fin n → ℚ) :
    (Finset (Fin n) → ℚ) →ₗ[ℚ] ℚ :=
  ∑ s : Finset (Fin n), (∏ i ∈ Finset.univ \ s, -v i) • LinearMap.proj s

private lemma evaluation_monomials {n : ℕ} (u v : Fin n → ℚ) :
    evaluation v (monomials u) = ∏ i, (u i - v i) := by
  classical
  simp [evaluation, monomials, sub_eq_add_neg, Finset.prod_add, LinearMap.sum_apply, mul_comm]

-- A basis chosen from the given vectors detects every functional detected by the whole family.
private lemma detecting_subfamily {α ι : Type} [Finite α] [Fintype ι] (v : α → ι → ℚ) :
    ∃ s : Finset α, s.card ≤ Fintype.card ι ∧ ∀ L : (ι → ℚ) →ₗ[ℚ] ℚ,
      (∃ x, L (v x) ≠ 0) → ∃ x ∈ s, L (v x) ≠ 0 := by
  classical
  obtain ⟨κ, f, hf, hspan, hli⟩ := exists_linearIndependent' ℚ v
  have : Finite κ := Finite.of_injective f hf
  let : Fintype κ := Fintype.ofFinite κ
  refine ⟨Finset.univ.image f, ?_, ?_⟩
  · rw [Finset.card_image_of_injective _ hf, Finset.card_univ]
    simpa only [Module.finrank_fintype_fun_eq_card] using hli.fintype_card_le_finrank
  · rintro L ⟨x, hx⟩
    by_contra! hz
    have hker : Submodule.span ℚ (Set.range (v ∘ f)) ≤ LinearMap.ker L := by
      refine Submodule.span_le.mpr ?_
      rintro _ ⟨k, rfl⟩
      exact hz (f k) (Finset.mem_image_of_mem _ (Finset.mem_univ k))
    apply hx
    apply hker
    rw [hspan]
    exact Submodule.subset_span ⟨x, rfl⟩

/--
Resolved true: Resolved affirmatively: B. Sambale (arXiv:2609.09052, 2026), Theorem 1, proves
that if left or right cosets C₁, …, Cₙ of subgroups of a group G leave A = G ∖ (C₁ ∪ ⋯ ∪ Cₙ)
nonempty, then G is the union of at most 2ⁿ left translates of A, so |A| ≥ |G|/2ⁿ for finite G.
The Kourovka Notebook (arXiv:1401.0300v49) marks Problem 21.115 solved (AI-found proof confirmed
by Sambale, and Sambale's preprint). Source: B. Sambale, On the complement of a union of cosets,
arXiv:2609.09052 (2026), https://arxiv.org/abs/2609.09052; E. I. Khukhro and V. D. Mazurov
(eds.), Unsolved Problems in Group Theory: The Kourovka Notebook, 21st issue, arXiv:1401.0300v49
(20 October 2026), Problem 21.115, https://arxiv.org/abs/1401.0300v49. Moved from
`OpenConjectures/GroupTheory/CosetUnionComplementBound`.
-/
theorem conjecture_holds : conjecture := by
  classical
  intro G _ _ n C hC ⟨w, hw⟩
  choose u v huv using fun i => coset_labels (hC i)
  let row (r : G) := monomials (fun i => u i r)
  let col (y : G) := evaluation (fun i => v i y)
  have hdetect (r y : G) : col y (row r) ≠ 0 ↔ ∀ i, r⁻¹ * y ∉ C i := by
    change evaluation _ (monomials _) ≠ 0 ↔ _
    rw [evaluation_monomials, Finset.prod_ne_zero_iff]
    simp only [Finset.mem_univ, true_implies, sub_ne_zero, ne_eq, huv]
  obtain ⟨s, hs, hsdetect⟩ := detecting_subfamily row
  have cover (y : G) : ∃ r ∈ s, ∀ i, r⁻¹ * y ∉ C i := by
    have h : ∀ i, (y * w⁻¹)⁻¹ * y ∉ C i := by simpa [mul_assoc] using hw
    obtain ⟨r, hr, hy⟩ := hsdetect (col y) ⟨y * w⁻¹, (hdetect _ y).2 h⟩
    exact ⟨r, hr, (hdetect r y).1 hy⟩
  let A := {x : G // ∀ i, x ∉ C i}
  let translate : (s × A) → G := fun p => (p.1 : G) * p.2.val
  have hsurj : Function.Surjective translate := by
    intro y
    obtain ⟨r, hr, hy⟩ := cover y
    exact ⟨(⟨r, hr⟩, ⟨r⁻¹ * y, hy⟩), mul_inv_cancel_left r y⟩
  calc
    Nat.card G ≤ Nat.card (s × A) := Nat.card_le_card_of_surjective translate hsurj
    _ = s.card * Nat.card A := by simp [Nat.card_prod]
    _ ≤ 2 ^ n * Nat.card A := Nat.mul_le_mul_right _ (by simpa using hs)

end MathlibExt.GroupTheory.CosetUnionComplementBoundWanted
