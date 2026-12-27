/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Algorithms.Lean.DynamicProgramming.Paragraph.Paths

/-! Two zero-width words give a real increasing path and the end charge only once. -/

namespace Cslib.Algorithms.Lean.Paragraph.TestsPaths

private def r : Style := ⟨0,fun _ => 0,fun _ => -3⟩
private def a : Word ℕ := ⟨7,0,0,.force,1⟩
example : ∃ p, BellmanFord.IsWeightedPath (edges r [a,a]) 0 (Fin.last 2) p ∧
    BellmanFord.pathWeight p = -2 ∧ p.map (fun e => e.target.val) = [1,2] := by
  apply (layout_iff_path r [a,a] [1,2] (-2)).mp; exact ⟨[[a],[a]],rfl,rfl,by decide⟩

end Cslib.Algorithms.Lean.Paragraph.TestsPaths
