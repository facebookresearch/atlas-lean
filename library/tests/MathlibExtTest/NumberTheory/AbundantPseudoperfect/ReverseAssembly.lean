/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.AbundantPseudoperfect.ReverseAssembly
import Mathlib.Tactic

/-!
# A squarefree pseudoperfect divisor
-/

open scoped ArithmeticFunction.sigma

namespace MathlibExt.NumberTheory.AbundantPseudoperfect

example {u n : ℕ} (hu : 2 ^ 20 ≤ u) (hp : ∀ p ∈ n.primeFactors, u ^ 20 ≤ p)
    (hm : 1 + 2 / (u : ℝ) ≤ ∑ p ∈ n.primeFactors, (1 : ℝ) / p) :
    ∃ d : ℕ, d ∣ n ∧ Squarefree d ∧ Nat.Pseudoperfect d := by
  obtain ⟨d, hd, h⟩ := pseudoperfect_factor hu
    (fun p hp' ↦ ⟨(Nat.mem_primeFactors.mp hp').1, hp p hp'⟩) hm
  exact ⟨d, hd.trans (Nat.prod_primeFactors_dvd n),
    (Nat.squarefree_prod_primeFactors n).squarefree_of_dvd hd, h⟩

end MathlibExt.NumberTheory.AbundantPseudoperfect
