/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Algorithms.Lean.DynamicProgramming.MinimaxSearch.Probes
meta import CSLibExt.Algorithms.Lean.DynamicProgramming.MinimaxSearch.Probes

/-! The toll is attached to the pivot, not the target. Equality is charged at a singleton. -/

namespace Cslib.Algorithms.Lean.MinimaxSearch.TestsProbes

private abbrev T : BinaryTree ℕ := .node 3 (.node 1 .nil .nil) (.node 10 .nil .nil)
example : probes 10 T = [3,10] ∧ probes 3 T = [3] ∧ probes 2 T = [3,1] := by decide
example : bill id 10 T = 13 ∧ bill id 3 T = 3 ∧ peak id T = 13 := by decide
example : probes (4 : ℕ) (.node 4 .nil .nil) = [4] := rfl

end Cslib.Algorithms.Lean.MinimaxSearch.TestsProbes
