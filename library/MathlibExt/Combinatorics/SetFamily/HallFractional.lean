/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.Order.Archimedean.Real.Basic
public import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-!
# Two equivalent fractional Hall conditions

Let `N : ι → Finset β` and let `w : β → ℝ` be nonnegative. The fractional Hall condition
`|S| ≤ w (⋃_{i ∈ S} N i)` for every `S ⊆ ι` is equivalent to the dual condition
`|{i | N i ⊆ T}| ≤ w T` for every `T ⊆ β`.

## Main declarations

* `Finset.card_le_sum_biUnion_iff`
-/

@[expose] public section

open scoped BigOperators

namespace Finset

/-- For nonnegative weights `w`, `|S| ≤ w (⋃_{i ∈ S} N i)` holds for every `S` if and only if
`|{i | N i ⊆ T}| ≤ w T` holds for every `T`. -/
theorem card_le_sum_biUnion_iff
    {ι β : Type*}
    [Fintype ι] [DecidableEq β]
    (N : ι → Finset β)
    (w : β → ℝ)
    (hw : ∀ b, 0 ≤ w b) :
    (∀ S : Finset ι,
      (S.card : ℝ) ≤ (S.biUnion N).sum w) ↔
    (∀ T : Finset β,
      ((Finset.univ.filter fun i => N i ⊆ T).card : ℝ) ≤ T.sum w) := by
  constructor
  · intro h T
    let A : Finset ι :=
      Finset.univ.filter fun i => N i ⊆ T
    have hAT : A.biUnion N ⊆ T := by
      intro b hb
      rcases Finset.mem_biUnion.mp hb with ⟨i, hiA, hib⟩
      have hiA' :
          i ∈ Finset.univ.filter (fun j => N j ⊆ T) := by
        simpa [A] using hiA
      exact (Finset.mem_filter.mp hiA').2 hib
    have hsum :
        (A.biUnion N).sum w ≤ T.sum w := by
      exact Finset.sum_le_sum_of_subset_of_nonneg hAT (by
        intro b _ _
        exact hw b)
    have hmain :
        (A.card : ℝ) ≤ (A.biUnion N).sum w :=
      h A
    simpa [A] using hmain.trans hsum
  · intro h S
    let T : Finset β := S.biUnion N
    let A : Finset ι :=
      Finset.univ.filter fun i => N i ⊆ T
    have hSA : S ⊆ A := by
      intro i hiS
      change i ∈ Finset.univ.filter (fun j => N j ⊆ T)
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ i, ?_⟩
      intro b hib
      change b ∈ S.biUnion N
      exact Finset.mem_biUnion.mpr ⟨i, hiS, hib⟩
    have hc : (S.card : ℝ) ≤ (A.card : ℝ) := by
      exact_mod_cast (Finset.card_le_card hSA)
    have hTA : (A.card : ℝ) ≤ T.sum w := by
      simpa [A] using h T
    simpa [T] using hc.trans hTA

end Finset
