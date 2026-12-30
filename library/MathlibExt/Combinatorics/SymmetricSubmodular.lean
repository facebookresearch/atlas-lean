/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Symmetric submodular functions are connectivity functions

Let `λ` be a symmetric (`λ X = λ Xᶜ`), submodular set function on a finite type with `λ ∅ = 0`.
Then `r X = (λ X + ∑ x ∈ X, λ {x}) / 2` is a normalised, monotone, submodular function with
`λ X = r X + r Xᶜ - r univ`, so `λ` is the connectivity function of `r`. Moreover `r` has no
coloops (`r (univ \ {e}) = r univ`) and satisfies `r X = r Xᶜ + ∑ x ∈ X, r {x} - r univ`.

## Main results

* `Finset.exists_monotone_submodular_connectivity_eq`: the representation.
-/

@[expose] public section

namespace Finset

/-- A normalised symmetric submodular set function `lf` on a finite type is the connectivity
function `X ↦ r X + r Xᶜ - r univ` of a normalised monotone submodular `r`; this `r` also satisfies
`r (univ \ {e}) = r univ` and `r Xᶜ + ∑ x ∈ X, r {x} - r univ = r X`. -/
theorem exists_monotone_submodular_connectivity_eq {α : Type*} [DecidableEq α] [Fintype α]
    (lf : Finset α → ℝ) (h_norm : lf ∅ = 0) (h_symm : ∀ X : Finset α, lf X = lf Xᶜ)
    (h_submod : ∀ X Y : Finset α, lf (X ∩ Y) + lf (X ∪ Y) ≤ lf X + lf Y) :
    ∃ r : Finset α → ℝ,
      r ∅ = 0 ∧
      (∀ X Y : Finset α, X ⊆ Y → r X ≤ r Y) ∧
      (∀ X Y : Finset α, r (X ∩ Y) + r (X ∪ Y) ≤ r X + r Y) ∧
      (∀ X : Finset α, r X + r Xᶜ - r Finset.univ = lf X) ∧
      (∀ e : α, r (Finset.univ \ {e}) = r Finset.univ) ∧
      (∀ X : Finset α, r Xᶜ + (∑ x ∈ X, r {x}) - r Finset.univ = r X) := by
  have h_univ : lf univ = 0 := by rw [h_symm, compl_univ, h_norm]
  have growth (A S : Finset α) (hd : Disjoint A S) :
      lf (A ∪ S) ≤ lf A + ∑ x ∈ S, lf {x} := by
    induction S using Finset.induction_on with
    | empty => simp
    | @insert a S ha ih =>
      obtain ⟨haA, hd'⟩ := disjoint_insert_right.mp hd
      have h := h_submod (A ∪ S) {a}
      rw [inter_singleton_of_notMem (notMem_union.mpr ⟨haA, ha⟩), h_norm, zero_add,
        union_singleton] at h
      rw [union_insert, sum_insert ha]
      linarith only [h, ih hd']
  have split_sum (X : Finset α) := sum_add_sum_compl X (fun x => lf {x})
  refine ⟨fun X => (lf X + ∑ x ∈ X, lf {x}) / 2, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simp [h_norm]
  · intro X Y hXY
    -- Grow the complement of Y to the complement of X by adding Y \ X.
    have h := growth Yᶜ (Xᶜ \ Yᶜ) disjoint_sdiff_self_right
    rw [union_sdiff_of_subset (compl_subset_compl.mpr hXY), compl_sdiff_compl,
      ← h_symm X, ← h_symm Y] at h
    linarith only [h, sum_sdiff (f := fun x => lf {x}) hXY]
  · intro X Y
    linarith only [h_submod X Y, sum_union_inter (s₁ := X) (s₂ := Y) (f := fun x => lf {x})]
  · intro X
    linarith only [h_symm X, split_sum X, h_univ]
  · intro e
    dsimp only
    rw [← compl_eq_univ_sdiff, ← h_symm {e}, h_univ, zero_add, ← split_sum {e}, sum_singleton]
  · intro X
    simp only [sum_singleton, add_self_div_two]
    linarith only [h_symm X, split_sum X, h_univ]

end Finset
