/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Combinatorics.SimpleGraph.RomanLabeling
meta import MathlibExt.Combinatorics.SimpleGraph.RomanLabeling
import Mathlib.Data.List.FinRange
meta import Mathlib.Data.List.FinRange

/-! Fixed twos force all undominated required vertices to be ones, not all vertices. -/

namespace SimpleGraph.TestsRomanLabeling

private def G : SimpleGraph (Fin 3) := ⊥
private instance : DecidableRel G.Adj := fun _ _ => isFalse id
private def check : IO Unit := do
  let X : Finset (Fin 3) := {0,1}; let D : Finset (Fin 3) := {1}
  unless (List.finRange 3).map (G.romanWithTwos X D) == [1,2,0] &&
      G.romanForcedOnes X D == {0} do throw (IO.userError "wrong forced ones")
#eval check

end SimpleGraph.TestsRomanLabeling
