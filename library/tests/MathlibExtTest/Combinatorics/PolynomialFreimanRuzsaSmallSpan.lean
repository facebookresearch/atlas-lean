/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Mathlib.Algebra.Group.Pointwise.Finset.Basic
import Mathlib.Tactic.NormNum
import MathlibExt.Combinatorics.PolynomialFreimanRuzsaSmallSpan

open MathlibExt.Combinatorics.PolynomialFreimanRuzsaBinaryWanted
open scoped Pointwise

-- At doubling two the bounds are constants, the same for every set and in every dimension.
example : ∃ p q : ℝ, 0 < p ∧ 0 < q ∧ ∀ (n : ℕ) (A : Finset (Fin n → ZMod 2)), A.Nonempty →
    ((A + A).card : ℝ) ≤ 2 * A.card → ∃ A' ⊆ A, (A.card : ℝ) / p ≤ A'.card ∧
      (Nat.card (Submodule.span (ZMod 2) (A' : Set (Fin n → ZMod 2))) : ℝ) ≤ q * A'.card := by
  obtain ⟨P, Q, hpos, h⟩ := conjecture_holds
  exact ⟨P.eval 2, Q.eval 2, (hpos 2 one_le_two).1, (hpos 2 one_le_two).2,
    fun n A hA hAA ↦ h n A 2 one_le_two hA hAA⟩

-- The conclusion fails for the empty set, since the span of its only subset has one element.
example (n : ℕ) (q : ℝ) : ¬∃ A' ⊆ (∅ : Finset (Fin n → ZMod 2)),
    (Nat.card (Submodule.span (ZMod 2) (A' : Set (Fin n → ZMod 2))) : ℝ) ≤ q * A'.card := by
  rintro ⟨A', hA', h⟩
  obtain rfl := Finset.subset_empty.1 hA'
  norm_num at h
