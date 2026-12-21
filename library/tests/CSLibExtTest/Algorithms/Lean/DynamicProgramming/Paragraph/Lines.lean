/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Algorithms.Lean.DynamicProgramming.Paragraph.Lines

/-! Gaps occur only inside a line. A free last line still must fit. -/

namespace Cslib.Algorithms.Lean.Paragraph.TestsLines

private def r : Style := ⟨6,fun s => (s:ℤ)^3,fun _ => 0⟩
private def a : Word ℕ := ⟨5,4,3,.optional,-2⟩
private def b : Word ℕ := ⟨5,1,200,.forbid,7⟩
example : lineCost r false 0 [a] = some 6 ∧ lineCost r true 0 [b] = some 0 := by decide
example : lineCost r true 0 [a,b] = none ∧ lineCost r false 0 [b] = none := by decide

end Cslib.Algorithms.Lean.Paragraph.TestsLines
