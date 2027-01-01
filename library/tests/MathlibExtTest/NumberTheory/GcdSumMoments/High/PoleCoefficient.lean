/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.GcdSumMoments.High.PoleCoefficient

open MetaMathlibExt

example {w : ℝ} (hw : 0 < w) :
    (iteratedDeriv 1 (fun s => (w : ℂ) ^ s * s) 1 / (Nat.factorial 1 : ℂ)).re =
      w * (perronPolynomial 1 (fun s => s)).eval (Real.log w) :=
  re_iteratedDeriv_cpow_mul 1 analyticAt_id hw
