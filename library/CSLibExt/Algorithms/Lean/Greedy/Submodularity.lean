/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Algorithms.Lean.Approximation.MaxNTimesCoverage
import Mathlib.Data.Finset.SDiff
import Mathlib.Tactic.Linarith

/-!
# Diminishing marginal returns

For real-valued functions on finite subsets of a type with decidable equality, diminishing
returns are equivalent to the union–intersection inequality. If the function is also monotone,
the gain from any finite set to another is at most the sum of the individual gains from adding
the new elements to the first set. The ambient type need not be finite, unlike the paper's
finite ground set.

## References

* G. L. Nemhauser, L. A. Wolsey and M. L. Fisher, "An Analysis of Approximations for Maximizing
  Submodular Set Functions—I", *Mathematical Programming* 14 (1978), 265–294, §2,
  Proposition 2.1(i)–(ii), pp. 269–270, and Proposition 2.2(iv′), pp. 270–271
  (the forward implication, using the telescoping estimate (2.1), p. 270).
-/

public section

namespace Cslib.Algorithms.Lean.Submodularity

open Finset MaxNTimesCoverage

variable {E : Type*} [DecidableEq E] {f : Finset E → ℝ}

private theorem union_sub_le_union_sub (hf : IsSubmodular f) {S T U : Finset E}
    (hST : S ⊆ T) (hU : Disjoint U T) :
    f (T ∪ U) - f T ≤ f (S ∪ U) - f S := by
  induction U using Finset.induction_on with
  | empty => simp
  | @insert x U hxU ih =>
    rw [disjoint_insert_left] at hU
    have hx : x ∉ T ∪ U := by simp [hU.1, hxU]
    have h := hf (S ∪ U) (T ∪ U) x (union_subset_union_left hST) hx
    simp only [union_insert]
    linarith only [ih hU.2, h]

private theorem union_sub_le_sum_marginals (hf : IsSubmodular f) {A U : Finset E}
    (hU : Disjoint U A) :
    f (A ∪ U) - f A ≤ ∑ x ∈ U, (f (insert x A) - f A) := by
  induction U using Finset.induction_on with
  | empty => simp
  | @insert x U hxU ih =>
    rw [disjoint_insert_left] at hU
    have hx : x ∉ A ∪ U := by simp [hU.1, hxU]
    have h := hf A (A ∪ U) x subset_union_left hx
    rw [union_insert, sum_insert hxU]
    linarith only [ih hU.2, h]

/-- **Diminishing marginal returns characterize submodularity.** Let `E` have decidable equality
and let `f` be real-valued on the finite subsets of `E`. The condition `IsSubmodular f`, that
`f (insert x B) - f B ≤ f (insert x A) - f A` for every `A ⊆ B` and `x ∉ B`, is equivalent to
`f (A ∪ B) + f (A ∩ B) ≤ f A + f B` for all `A, B`.

Moreover, if `f` is monotone under inclusion and satisfies diminishing returns, then
`f B - f A ≤ ∑ x ∈ B \ A, (f (insert x A) - f A)` for all `A, B`, even when `A ⊈ B`.
The sum is zero if `B \ A` is empty. Neither assertion requires `f ∅ = 0` or a finite ambient
`E`.

Source: Nemhauser, Wolsey and Fisher (1978), §2, Proposition 2.1(i)–(ii) and the forward
implication to Proposition 2.2(iv′) (via (2.1)). -/
theorem isSubmodular_iff_union_inter_le_and_marginal_sum (f : Finset E → ℝ) :
    (IsSubmodular f ↔ ∀ A B, f (A ∪ B) + f (A ∩ B) ≤ f A + f B) ∧
      (Monotone f → IsSubmodular f → ∀ A B,
        f B - f A ≤ ∑ x ∈ B \ A, (f (insert x A) - f A)) := by
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · intro hf A B
    have h := union_sub_le_union_sub hf (S := A ∩ B) (T := A) (U := B \ A)
      inter_subset_left disjoint_sdiff_self_left
    have hB : A ∩ B ∪ (B \ A) = B := by
      rw [union_comm, inter_comm A B, sdiff_union_inter]
    rw [union_sdiff_self_eq_union, hB] at h
    linarith only [h]
  · intro hf A B x hAB hxB
    have h := hf (insert x A) B
    rw [insert_union, union_eq_right.mpr hAB, insert_inter_of_notMem hxB,
      inter_eq_left.mpr hAB] at h
    linarith only [h]
  · intro hmono hf A B
    have h := union_sub_le_sum_marginals hf (A := A) (U := B \ A) disjoint_sdiff_self_left
    rw [union_sdiff_self_eq_union] at h
    exact (sub_le_sub_right (hmono (show B ⊆ A ∪ B from subset_union_right)) _).trans h

end Cslib.Algorithms.Lean.Submodularity
