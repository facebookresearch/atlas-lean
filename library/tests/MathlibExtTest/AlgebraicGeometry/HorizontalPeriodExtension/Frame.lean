/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.AlgebraicGeometry.HorizontalPeriodExtension.Frame

/-! # Frame coordinates on a fixed subspace -/

namespace MathlibExt.AlgebraicGeometry.HorizontalPeriodExtension

example {r k : ℕ} {s : Fin k → EuclideanSpace ℂ (Fin r)}
    (h : LinearIndependent ℂ s) : ∃ l, samples s l = (1 : Matrix (Fin k) (Fin k) ℂ) := by
  obtain ⟨l, hl⟩ := exists_dual h
  exact ⟨l, isDual_iff_samples.mp hl⟩

end MathlibExt.AlgebraicGeometry.HorizontalPeriodExtension
