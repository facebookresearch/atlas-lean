/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Analysis.Complex.DiskEvaluation

open Metric MeasureTheory Real
open scoped ComplexConjugate

example {u : ℂ} (hu : ‖u‖ < 1) :
    ∫ z in closedBall (0 : ℂ) 1, u / (1 - u * conj z) * (conj u / (1 - conj u * z)) =
      π • (-Complex.log (1 - (‖u‖ : ℂ) ^ 2)) := by
  rw [Complex.integral_kernel_mul_kernel hu hu, mul_comm (conj u) u, Complex.mul_conj,
    Complex.normSq_eq_norm_sq, Complex.ofReal_pow]
