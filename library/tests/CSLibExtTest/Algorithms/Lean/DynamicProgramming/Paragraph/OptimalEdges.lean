/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Algorithms.Lean.DynamicProgramming.Paragraph.OptimalEdges
meta import CSLibExt.Algorithms.Lean.DynamicProgramming.Paragraph.OptimalEdges

/-! All optimal paths survive, even when one candidate omits the intermediate boundary. -/

namespace Cslib.Algorithms.Lean.Paragraph.TestsOptimalEdges

private def check : IO Unit := do
  let r : Style := ⟨2,fun _ => 0,fun _ => 0⟩; let a : Word ℕ := ⟨0,1,0,.optional,0⟩
  let tied := (optimalEdges r [a,a]).map (fun e => (e.source.val,e.target.val))
  unless tied.contains (0,1) && tied.contains (1,2) && tied.contains (0,2) do
    throw (IO.userError "tie lost")
  unless checkBounds r [a,a] (prefixBounds r [a,a]) &&
      !checkBounds r [a,a] (fun i => if i=0 then some 0 else none) do
    throw (IO.userError "dishonest unreachable label accepted")
#eval check

end Cslib.Algorithms.Lean.Paragraph.TestsOptimalEdges
