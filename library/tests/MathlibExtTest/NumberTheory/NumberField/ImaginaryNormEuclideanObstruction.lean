/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.NumberField.ImaginaryNormEuclideanObstruction

-- The discriminant −15 presentation has no norm division, independently of the class group.
example : ¬ ∀ x y : QuadraticAlgebra ℤ (-4) 1, y ≠ 0 →
    ∃ q, |(x-y*q).norm| < |y.norm| := fun H ↦ by
  have hh := QuadraticAlgebra.normEuclidean_imaginary_only (D := 15) (by decide) H
  omega
