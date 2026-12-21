/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Algorithms.Lean.Geometry.CircularCover.Catalog
meta import CSLibExt.Algorithms.Lean.Geometry.CircularCover.Catalog
import Mathlib.Data.Fin.VecNotation
meta import Mathlib.Data.Fin.VecNotation

/-! Compare purchase cost to number of arcs, preserve duplicate IDs, and distinguish failures. -/

namespace Cslib.Algorithms.Lean.CircularCover.TestsCatalog

private def check : IO Unit := do
  let input : Array (Arc × ℚ≥0) := #[(.whole,7),(.span 0 (1/2),3),
    (.span (1/2) 0,1),(.span 0 (1/2),1/3)]
  unless catalog input == .bought (4/3) {2,3} do throw (IO.userError "wrong purchase or ID")
  unless catalog #[(.span 0 0,0),(.whole,0)] == .bought 0 {1} do throw (IO.userError "whole turn")
  unless catalog #[] == .uncovered 0 1 && catalog #[(.whole,0),(.span (-1) 0,0)] == .invalid 1 do
    throw (IO.userError "missing coverage versus malformed coordinates")
#eval check

end Cslib.Algorithms.Lean.CircularCover.TestsCatalog
