/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.NumberTheory.ArithmeticFunction.OddPerfectSupport.Batches

/-!
# Small trees for exact exponents of five

These exponents force enough additional prime divisors, or restrict
the abundance sufficiently, to check several cases together.
-/

@[expose] public noncomputable section

namespace MetaMathlibExt.OddPerfectSupport

set_option maxRecDepth 300000 in
set_option maxHeartbeats 16000000 in
-- Allow the kernel to reduce a whole batch of finite search trees.
/-- Exclusion of the initial state for each of the nine indicated
positive exponents of five. -/
theorem short_cases :
    ∀ e ∈ [8, 14, 16, 18, 20, 24, 26, 28, 34], Excludes (e == 0) (startAt e) := by
  apply initial_checks
  decide +kernel

end MetaMathlibExt.OddPerfectSupport
