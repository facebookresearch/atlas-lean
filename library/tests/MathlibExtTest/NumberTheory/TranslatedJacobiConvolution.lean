/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.TranslatedJacobiConvolution

example {F : Type*} [Field F] [Fintype F] (χ : MulChar F ℂ) :
    ∑ x : F, χ x * χ⁻¹ (-x) = χ⁻¹ (-1) * ((Fintype.card F : ℂ) - 1) := by
  simpa using FiniteField.jacobi_convolution_all F χ χ⁻¹ 0
