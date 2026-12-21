/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Algorithms.Lean.Graph.MinimumFill.Positions

/-! The empty elimination list certifies chordality of the empty graph. -/

namespace Cslib.Algorithms.Lean.MinimumFill.TestsPositions

example (G : SimpleGraph (Fin 0)) : G.IsChordal :=
  chordal_of_order G (l := []) (by simp) (by trivial)

end Cslib.Algorithms.Lean.MinimumFill.TestsPositions
