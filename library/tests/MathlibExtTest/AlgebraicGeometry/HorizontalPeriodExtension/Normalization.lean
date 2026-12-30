/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.AlgebraicGeometry.HorizontalPeriodExtension.Normalization

/-! # Normalized frame determinant -/

namespace MathlibExt.AlgebraicGeometry.HorizontalPeriodExtension

example {r k : ℕ} {U : Submodule ℂ (EuclideanSpace ℂ (Fin r))}
    {s : Fin k → EuclideanSpace ℂ (Fin r)}
    {l : Fin k → EuclideanSpace ℂ (Fin r) →L[ℂ] ℂ} (hs : IsFrame U s)
    (h : (samples s l).det ≠ 0) :
    ∃ u, IsFrame U u ∧ (samples u l).det = 1 := by
  obtain ⟨u, hu, hl⟩ := hs.normalize h
  exact ⟨u, hu, by rw [isDual_iff_samples.mp hl, Matrix.det_one]⟩

end MathlibExt.AlgebraicGeometry.HorizontalPeriodExtension
