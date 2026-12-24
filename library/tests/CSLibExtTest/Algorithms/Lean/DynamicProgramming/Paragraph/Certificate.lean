/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Algorithms.Lean.DynamicProgramming.Paragraph.Certificate
meta import CSLibExt.Algorithms.Lean.DynamicProgramming.Paragraph.Certificate

/-! Reject clipped/decreasing/missing cuts, false scores, and suboptimal layouts. -/

namespace Cslib.Algorithms.Lean.Paragraph.TestsCertificate

private def check : IO Unit := do
  let r : Style := ⟨4,fun s => s,fun _ => 0⟩; let a : Word ℕ := ⟨88,1,1,.optional,0⟩
  let xs := [a,a]; let d := prefixBounds r xs
  unless verify r xs [2] 0 d && !verify r xs [1,2] 3 d && !verify r xs [2] 9 d do
    throw (IO.userError "invalid optimum certificate")
  for bad in [[1,1,2],[3],[0,2],[2,1],[1],[]] do
    unless (replay r xs bad).isNone do throw (IO.userError "malformed break list accepted")
#eval check

end Cslib.Algorithms.Lean.Paragraph.TestsCertificate
