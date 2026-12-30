/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.AbundantPseudoperfect.LiftPerfect
import Mathlib.Tactic

/-!
# Lifting the representation of six
-/

open scoped ArithmeticFunction.sigma

namespace MathlibExt.NumberTheory.AbundantPseudoperfect

example {m : ℕ} (hm : 0 < m) : Nat.Pseudoperfect (6 * m) := by
  apply pseudoperfect_of_dvd (by positivity) (Nat.dvd_mul_right 6 m)
  exact ⟨by decide, {1, 2, 3}, by decide, by decide⟩

end MathlibExt.NumberTheory.AbundantPseudoperfect
