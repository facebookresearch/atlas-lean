/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Algorithms.Lean.DynamicProgramming.Kemeny.Recurrence

/-! Last-candidate extensions read directed costs into the last candidate. -/

namespace Cslib.Algorithms.Lean.Kemeny.TestsRecurrence

example : extend (fun x y => x+2*y) {0,1} 2 (3,[1,0]) = (12,[1,0,2]) := by decide

end Cslib.Algorithms.Lean.Kemeny.TestsRecurrence
