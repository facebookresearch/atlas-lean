/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Algorithms.Lean.Graph.OneSidedCrossing
meta import CSLibExt.Algorithms.Lean.Graph.OneSidedCrossing
import Mathlib.Data.List.Permutation

/-! A nine-by-three graph forces one of three pairwise preferences to be violated. -/

namespace Cslib.Algorithms.Lean.OneSidedCrossing.TestsOptimizer

private abbrev U : List ℕ := [1,2,3,4,5,6,7,8,9]
private abbrev E : List (ℕ × ℕ) :=
  [(2,10),(4,10),(9,10),(1,20),(6,20),(8,20),(3,30),(5,30),(7,30)]

-- Independent bound on all six permutations, directly on the original edge-pair count.
set_option maxRecDepth 4096 in
example : ∀ q ∈ ([10,20,30] : List ℕ).permutations', 13 ≤ (E.product E).countP (fun z =>
    decide (U.idxOf z.1.1 < U.idxOf z.2.1 ∧ q.idxOf z.2.2 < q.idxOf z.1.2)) := by decide

private def check : IO Unit := do
  let W := [30,10,77,20]
  let some (k,q) := checked U W E | throw (IO.userError "rejected valid graph")
  unless q.mergeSort == [10,20,30,77] && k == 13 do
    throw (IO.userError "lost isolated label or wrong minimum")
  let c := pairCost U E
  unless value (fun a b => min (c a b) (c b a)) W == 12 do throw (IO.userError "pair bound")
  unless (checked U W ((2,10)::E)).isNone && (checked U W ((0,10)::E)).isNone &&
      (checked U W ((1,40)::E)).isNone && (checked U (10::W) E).isNone do
    throw (IO.userError "malformed simple graph")
  unless checked ([] : List ℕ) ([] : List ℕ) [] == some (0,[]) do throw (IO.userError "empty graph")
#eval check

end Cslib.Algorithms.Lean.OneSidedCrossing.TestsOptimizer
