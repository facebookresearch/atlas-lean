/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.AbundantPseudoperfect.DenseBlock
import Mathlib.Tactic

/-!
# A common interval reaching each individual quotient
-/

open scoped ArithmeticFunction.sigma

namespace MathlibExt.NumberTheory.AbundantPseudoperfect

example {u : ℕ} {P : Finset ℕ} (hu : 16 ≤ u) (hp : ∀ p ∈ P, Nat.Prime p)
    (hb : ∀ p ∈ P, u ^ 20 ≤ p ∧ p ≤ u ^ 21) (hc : u ^ 19 ≤ P.card) :
    let a := ∏ p ∈ P, p
    ∃ l, ∀ p ∈ P, Cover a.properDivisors l (a / p) := by
  intro a
  obtain ⟨l, w, hcov, _, hw⟩ := dense_interval hu hp hb hc
  refine ⟨l, fun p h j hj ↦ hcov j (hj.trans ?_)⟩
  have ha : 0 < a := Finset.prod_pos fun q hq ↦ (hp q hq).pos
  have hp' := (hp p h).pos
  have hs : (1 : ℝ) / p ≤ w / (a : ℝ) :=
    (Finset.single_le_sum (f := fun q : ℕ ↦ (1 : ℝ) / q)
      (fun _ _ ↦ by positivity) h).trans hw
  rw [div_le_div_iff₀ (by positivity) (by positivity), one_mul] at hs
  exact (Nat.div_le_div_right (show a ≤ w * p by exact_mod_cast hs)).trans
    (by rw [Nat.mul_div_cancel _ hp'])

end MathlibExt.NumberTheory.AbundantPseudoperfect
