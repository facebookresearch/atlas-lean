/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Algorithms.Lean.DynamicProgramming.OfflinePacking.Certificate
meta import CSLibExt.Algorithms.Lean.DynamicProgramming.OfflinePacking.Certificate

/-! An original occurrence cannot be repeated to impersonate an equal-sized item. -/

namespace Cslib.Algorithms.Lean.OfflinePacking.TestsCertificate

private def check : IO Unit := do
  unless verify [3,3] 6 1 [[0,1]] && !verify [3,3] 6 1 [[0,0]] &&
      !verify [3,3] 6 2 [[0,1],[]] && !verify [3,3] 5 1 [[0,1]] do
    throw (IO.userError "incorrect certificate acceptance")
  unless oversized [3,8,3,9] 7 == some 1 do throw (IO.userError "wrong offending position")
#eval check

end Cslib.Algorithms.Lean.OfflinePacking.TestsCertificate
