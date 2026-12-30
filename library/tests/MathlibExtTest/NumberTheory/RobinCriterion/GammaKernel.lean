/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.RobinCriterion.GammaKernel

/-! # Summability at the first integral argument above the pole -/

namespace MetaMathlibExt.Robin

example : Summable (fun j : ℕ => 1 / ((2 : ℝ) * (2 * (j + 1 : ℝ) + 1) *
    (2 * (j + 1 : ℝ) + 2))) :=
  (gammaKernel_hasSum (s := 2) (by norm_num)).summable

end MetaMathlibExt.Robin
