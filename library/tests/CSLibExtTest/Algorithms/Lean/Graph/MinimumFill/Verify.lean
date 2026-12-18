/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Algorithms.Lean.Graph.MinimumFill.Verify
meta import CSLibExt.Algorithms.Lean.Graph.MinimumFill.Verify

/-! A non-chordal proposed augmentation or an illegal pair is rejected. -/

namespace Cslib.Algorithms.Lean.MinimumFill.TestsVerify

private def check : IO Unit := do
  let i : MetaMathlibExt.Complexity.NPComplete.MinimumFillIn.MinimumFillInInstance :=
    (4,[(0,1),(1,2),(2,3),(3,0)],1)
  unless verify i 1 [0,1,2,3] [(3,1)] && !verify i 0 [0,1,2,3] [] &&
      !verify i 2 [0,1,2,3] [(3,1),(1,3)] && !verify i 1 [0,1,2,2] [(1,3)] do
    throw (IO.userError "invalid certificate")
  unless (checked (2,[(0,1),(1,0)],2)).isNone && (checked (2,[(2,1)],2)).isNone &&
      (checked (3,[(1,1)],2)).isNone do throw (IO.userError "malformed input")
#eval check

end Cslib.Algorithms.Lean.MinimumFill.TestsVerify
