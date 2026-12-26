/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.AbundantPseudoperfect.DyadicMass
import Mathlib.Tactic

/-!
# A first block with a trivial tail
-/

open scoped ArithmeticFunction.sigma

namespace MathlibExt.NumberTheory.AbundantPseudoperfect

example {P : Finset ℕ} {u : ℕ} (hu : 2 ^ 20 ≤ u)
    (hp : ∀ p ∈ P, Nat.Prime p ∧ u ^ 20 ≤ p ∧ p < (2 * u) ^ 20) :
    ∃ a L W : ℕ, a ∣ ∏ p ∈ P, p ∧ Cover a.properDivisors L W ∧
      (∑ p ∈ P, (1 : ℝ) / p) ≤ (W : ℝ) / a + 1 / u := by
  have h : Cover (Nat.properDivisors 1) 0 0 := by
    intro j hj
    exact ⟨∅, Finset.empty_subset _, by simp [Nat.eq_zero_of_le_zero hj]⟩
  obtain ⟨a, L, W, hd, _, hs, _, _, hw⟩ :=
    prepend (P := P) hu (fun p h ↦ ⟨(hp p h).1, Nat.coprime_one_right _, (hp p h).2⟩)
      (by decide) h (by simp) (Or.inl rfl)
  exact ⟨a, L, W, by simpa using hd, hs, by simpa using hw⟩

end MathlibExt.NumberTheory.AbundantPseudoperfect
