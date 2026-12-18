/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Algorithms.Lean.Greedy.RouteFuel.Certificate
meta import CSLibExt.Algorithms.Lean.Greedy.RouteFuel.Certificate
import Mathlib.Algebra.Order.Field.Rat

/-! Moving a purchase between equal-price stations can preserve optimality. -/

namespace Cslib.Algorithms.Lean.RouteFuel.TestsCertificate

private def check : IO Unit := do
  let r : List (ℚ × ℚ) := [(2,1),(2,1)]
  unless optimalPlan 3 0 r [2,0] && optimalPlan 3 0 r [1,1] && !optimalPlan 3 0 r [2,1] do
    throw (IO.userError "tie, or gratuitous surplus")
#eval check

end Cslib.Algorithms.Lean.RouteFuel.TestsCertificate
