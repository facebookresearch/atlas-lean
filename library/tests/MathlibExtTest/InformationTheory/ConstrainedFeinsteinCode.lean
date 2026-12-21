/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.InformationTheory.ConstrainedFeinsteinCode

open InformationTheory Finset

-- A prior supported outside the allowed singleton still permits an encoder into that set.
example := constrained_feinstein_code (fun x : Bool => if x then 1 else 0)
  (fun x y : Bool => if x=y then 1 else 0) (by intro x; cases x <;> norm_num) (by norm_num)
  (by intros; split <;> norm_num) (by simp) {false} (singleton_nonempty false) 2 (by decide)
  (by norm_num : (0:ℝ) < 2)
