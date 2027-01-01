/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Algorithms.Lean.Graph.TreeOrienteering.Model
meta import CSLibExt.Algorithms.Lean.Graph.TreeOrienteering.Model

/-! An edge returning from a leaf is a separate, charged traversal of the same edge. From a label
outside the tree only the empty route exists, and it does not stay in the tree. -/

namespace Cslib.Algorithms.Lean.TreeOrienteering.TestsModel

private abbrev star : Tree := ((Tree.tip 0).graft 2 (.tip 1)).graft 3 (.tip 2)

example : star.Route 0 [1,0,2] 2 7 := by
  apply Tree.Route.move (d := 2) (c := 5) (by simp [Tree.Step,Tree.root])
  apply Tree.Route.move (d := 2) (c := 3) (by simp [Tree.Step,Tree.root])
  exact Tree.Route.move (d := 3) (by simp [Tree.Step,Tree.root]) (.stay 2)

example (w : ℕ) : ¬ star.Step 1 w 2 := by simp [Tree.Step,Tree.root]
example : Tree.seen 0 [1,0,2] = {0,1,2} := by decide
example : (Tree.tip 0).Route 7 [] 7 0 ∧ ¬ Tree.seen 7 [] ⊆ (Tree.tip 0).verts :=
  ⟨.stay 7,by decide⟩

end Cslib.Algorithms.Lean.TreeOrienteering.TestsModel
