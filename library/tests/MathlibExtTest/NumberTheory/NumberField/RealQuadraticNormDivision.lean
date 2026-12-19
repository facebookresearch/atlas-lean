/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.NumberField.RealQuadraticNormDivision

example (x : ℤ√(3 : ℤ)) (y : ℤ√(3 : ℤ)) (hy : y ≠ 0) : ∃ q, |(x-y*q).norm| < |y.norm| := by
  obtain ⟨q, -, hq⟩ := Zsqrtd.real_quadratic_norm_division (Or.inr rfl) x y hy
  exact ⟨q, hq⟩
