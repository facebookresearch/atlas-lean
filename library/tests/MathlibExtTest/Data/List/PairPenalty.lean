/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Data.List.PairPenalty

/-! The direction and each occurrence of a pair affect the price. -/

namespace List.PairPenalty.TestsPairPenalty

example : total (fun x y : ℕ => if x<y then 1 else 5) [2,0,1] = 11 := by decide
example : total (fun _ _ : ℕ => 3) [1,1,1] = 9 := by decide

end List.PairPenalty.TestsPairPenalty
