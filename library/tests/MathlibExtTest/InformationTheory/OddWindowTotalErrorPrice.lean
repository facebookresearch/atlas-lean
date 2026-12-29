/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.InformationTheory.OddWindowTotalErrorPrice
import Mathlib.Tactic

/-! # Total-error slack for adjacent cyclic reports

Sampling neighboring pairs in a fixed cycle gives a different error model with a separate global
allowance. Derived here. -/

namespace OddWindowTotalErrorPriceTest
open MathlibExt.InformationTheory.OddWindowTotalErrorPrice

example : legal 1 2 0 (fun j ↦ if j=0 then 2 else -1) (fun _ ↦ -1) := by
  norm_num [legal, Finset.sum_range_succ]

end OddWindowTotalErrorPriceTest
