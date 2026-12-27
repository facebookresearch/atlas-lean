/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Algorithms.Lean.DynamicProgramming.Paragraph
meta import CSLibExt.Algorithms.Lean.DynamicProgramming.Paragraph

/-! Longest-fit greedy leaves an expensive interior line on widths 3,2,2,5. -/

namespace Cslib.Algorithms.Lean.Paragraph.TestsSolve

private def w (id width : ℕ) : Word ℕ := ⟨id,width,1,.optional,0⟩
private def check : IO Unit := do
  let r : Style := ⟨6,fun s => (s:ℤ)^3,fun _ => 0⟩
  let xs := [w 7 3,w 7 2,w 9 2,w 8 5]
  unless assess r (xs.splitAtEnds 0 [2,3,4]) == some 64 && solve r xs == some (28,[1,3,4]) do
    throw (IO.userError "greedy versus minimum total demerit")
  unless solve r ([] : List (Word ℕ)) == some (0,[]) && (solve r [w 0 7]).isNone do
    throw (IO.userError "empty or overlong final word")
#eval check

end Cslib.Algorithms.Lean.Paragraph.TestsSolve
