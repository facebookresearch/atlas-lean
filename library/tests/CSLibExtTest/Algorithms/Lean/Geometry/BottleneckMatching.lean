/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Algorithms.Lean.Geometry.BottleneckMatching
meta import CSLibExt.Algorithms.Lean.Geometry.BottleneckMatching

/-! A mask that allows only two crossing chords cannot yield a perfect planar matching. -/

namespace Cslib.Algorithms.Lean.BottleneckMatching.TestsSolve

private def check : IO Unit := do
  let crossOnly := fun i j : ℕ => (i,j) == (0,2) || (i,j) == (1,3)
  let cost := fun i j : ℕ => if crossOnly i j then 0 else 9
  unless (solve crossOnly cost 4).isNone do throw (IO.userError "crossing accepted")
  let some z := solve (fun _ _ => true) cost 4 | throw (IO.userError "valid matching rejected")
  unless z.score == 9 do throw (IO.userError "minimum chose an illegal cheap chord")
  unless (solve (fun _ _ => false) cost 0).isSome && (solve (fun _ _ => true) cost 5).isNone do
    throw (IO.userError "empty and odd are different")
#eval check

end Cslib.Algorithms.Lean.BottleneckMatching.TestsSolve
