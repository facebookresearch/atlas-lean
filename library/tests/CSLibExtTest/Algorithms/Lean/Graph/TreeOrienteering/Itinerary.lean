/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Algorithms.Lean.Graph.TreeOrienteering.Itinerary
meta import CSLibExt.Algorithms.Lean.Graph.TreeOrienteering.Itinerary

/-! The order of joining two itineraries matters when the terminal is on the left. -/

namespace Cslib.Algorithms.Lean.TreeOrienteering.TestsItinerary

private abbrev A := (Tree.tip 0).graft 3 (.tip 1)
private abbrev B := (Tree.tip 2).graft 1 (.tip 3)
example : (join A B 2 1 ⟨3,5,[1]⟩ ⟨2,7,[3,2]⟩).stops = [2,3,2,0,1] := by decide
example : (join A B 2 3 ⟨6,5,[1,0]⟩ ⟨1,7,[3]⟩).stops = [1,0,2,3] := by decide

end Cslib.Algorithms.Lean.TreeOrienteering.TestsItinerary
