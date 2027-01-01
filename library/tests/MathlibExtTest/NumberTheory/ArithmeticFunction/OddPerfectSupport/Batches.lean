/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.ArithmeticFunction.OddPerfectSupport.Batches

/-! # One forced step and an empty suffix -/

namespace MetaMathlibExt.OddPerfectSupport

example : Excludes false (startAt 24) := by
  apply Excludes.step
  apply Excludes.split 1
  · exact Excludes.check (by decide +kernel)
  exact Excludes.check (by decide +kernel)

end MetaMathlibExt.OddPerfectSupport
