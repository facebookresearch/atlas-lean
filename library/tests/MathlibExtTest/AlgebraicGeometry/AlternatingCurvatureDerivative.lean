/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.AlgebraicGeometry.AlternatingCurvatureDerivative

open MathlibExt.AlgebraicGeometry SmoothHarmonicBundleGeometry HarmonicChernWeilFormulas
open scoped Matrix.Norms.Elementwise ContDiff

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.instanceSearchTypes false

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {r : ℕ}
  {A : E → E →L[ℝ] Matrices r} {x : E}

-- The omission signs agree with Mathlib's actual exterior derivative in degree four.
example (hA : ContDiffAt ℝ ∞ A x) (h0 : A x = 0)
    (α : E → E [⋀^Fin 4]→L[ℝ] ℝ) (hd : DifferentiableAt ℝ α x)
    (he : ∀ y v, α y v = (chernWeilPolynomial r 2 (localCurvature A y) v).re) :
    extDeriv α x = 0 := by
  apply ContinuousAlternatingMap.ext
  intro v
  rw [extDeriv_apply hd]
  simp only [he]
  exact (chernWeilPolynomial_normal (by decide : 0 < 2) hA h0).2 v
