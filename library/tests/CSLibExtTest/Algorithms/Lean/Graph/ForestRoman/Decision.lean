/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Algorithms.Lean.Graph.ForestRoman.Decision
meta import CSLibExt.Algorithms.Lean.Graph.ForestRoman.Decision
import Mathlib.Data.List.FinRange
meta import Mathlib.Data.List.FinRange

/-! Adjacent twos may be necessary; isolated components pay their own price. -/

namespace Cslib.Algorithms.Lean.ForestRoman.TestsDecision
open Cslib.Algorithms.Lean.ForestRoman.Decision

private def check : IO Unit := do
  let ds := [(0,1),(0,2),(0,3),(0,4),(1,5),(1,6),(1,7)]
  let some (v,f) := encoded (9,ds,5) | throw (IO.userError "double star plus singleton rejected")
  unless v == 5 && (List.finRange 9).map f == [2,2,0,0,0,0,0,0,1] do
    throw (IO.userError "the adjacent twos and isolated one are forced")
  unless (encoded (3,[(0,1),(1,2),(2,0)],4)).isNone &&
      (encoded (0,[],0)).map Prod.fst == some 0 do throw (IO.userError "cycle or empty boundary")
#eval check

end Cslib.Algorithms.Lean.ForestRoman.TestsDecision
