/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Probability.ReversedPrioritySentinelOverlap
import Mathlib.Tactic

/-! # Reversed priority and common-sentinel measurements

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version, §2.3.3, first witnesses and union counting, pp. 29–30. Vadhan uses a canonical first witness to count assignments. The shared-ranking mixture, reversed experiment and overlap inverse are proved here. -/

namespace ReversedPrioritySentinelOverlapTest
open MathlibExt.Probability.ReversedPrioritySentinelOverlap
example : IsMinOn (fun i : ℕ ↦ (i:ℤ)) ({1,3} : Finset ℕ) 1 := by simp [isMinOn_iff]
example (r : ℕ → ℤ) (inj : Function.Injective r) :
    ¬(IsMinOn r ({1,3} : Finset ℕ) 1 ∧ IsMinOn (fun i ↦ -r i) ({1,2,3} : Finset ℕ) 1) :=
  ((calibrate {1,3} {1,2,3} 1 3 (by decide) (by simp) (by simp) (by simp) (by simp) 1
    one_pos).1 r).2 inj
end ReversedPrioritySentinelOverlapTest
