/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Analysis.Numerical.StormerVerletSymplectic
import Mathlib.Algebra.Order.Star.Real
import Mathlib.Analysis.Calculus.ContDiff.Operations

open Matrix

namespace MathlibExt.Analysis.Numerical

-- A backward step with mixed second derivatives, using the momentum-first sign convention.
example (p q : Fin 2 → ℝ) :
    let U := fun x : Fin 2 → ℝ ↦ x 0 * x 1
    let b := Pi.basisFun ℝ (Fin 2)
    let gradU := fun x i ↦ fderiv ℝ U x (b i)
    let Φ := fun z ↦ (stormerVerletMomentum 1 gradU (-1) (Prod.swap z)).swap
    let A := LinearMap.toMatrix (b.prod b) (b.prod b) (fderiv ℝ Φ (p, q)).toLinearMap
    Aᵀ * (-J (Fin 2) ℝ) * A = -J (Fin 2) ℝ := by
  intro U b gradU Φ A
  have hU : ContDiff ℝ 2 U := by unfold U; fun_prop
  have hA : A ∈ symplecticGroup (Fin 2) ℝ :=
    stormerVerletMomentum_symplectic 1 PosDef.one U hU (-1) p q
  rw [Matrix.mul_neg, Matrix.neg_mul, SymplecticGroup.mem_iff'.mp hA]

end MathlibExt.Analysis.Numerical
