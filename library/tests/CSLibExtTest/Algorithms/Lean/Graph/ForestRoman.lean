/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Algorithms.Lean.Graph.ForestRoman
meta import CSLibExt.Algorithms.Lean.Graph.ForestRoman
import Mathlib.Data.List.FinRange
meta import Mathlib.Data.List.FinRange

/-! Tariffs may be nonmonotone, and protection may be supplied by a nonrequired vertex. -/

namespace Cslib.Algorithms.Lean.ForestRoman.TestsSolve

private def G : SimpleGraph (Fin 3) := SimpleGraph.fromRel fun i j => i.val=0 ∧ j.val=1
private instance : DecidableRel G.Adj := fun u v => inferInstanceAs
  (Decidable (u ≠ v ∧ ((u.val=0 ∧ v.val=1) ∨ (v.val=0 ∧ u.val=1))))
private def w (i : Fin 3) (t : ℕ) := if i=1 ∧ t=2 then 1 else if t=0 then 0 else 9
private def check : IO Unit := do
  let some (k,f) := solve G {0} w | throw (IO.userError "expected forest")
  unless k == 1 && (List.finRange 3).map f == [0,2,0] do throw (IO.userError "wrong original label")
#eval check

end Cslib.Algorithms.Lean.ForestRoman.TestsSolve
