/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Analysis.Complex.SeveralVariables.PuncturedReciprocalObstruction
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Analysis.Calculus.FDeriv.Mul

/-! # Tests for the reciprocal obstruction on punctured complex two-space -/

open MathlibExt.SeveralComplexVariables

namespace MathlibExtTest.Analysis.Complex.SeveralVariables.PuncturedReciprocalObstruction

-- In particular no entire function takes these values on the punctured axis.
example : ¬ ∃ g : EuclideanSpace ℂ (Fin 2) → ℂ,
    Differentiable ℂ g ∧ ∀ w : ℂ, w ≠ 0 → g !₂[0, w] = -1 / w :=
  fun ⟨g, hg, hgw⟩ ↦ not_exists_differentiableAt_eq_neg_inv
    ⟨g, fun p _ ↦ hg p, (eventually_nhdsWithin_of_forall fun w hw ↦ hgw w hw).frequently⟩

-- Off the hyperplane `w = 0` the function `-1 / w` is holomorphic and has these values, so what
-- fails is holomorphy at the points `(z, 0)` with `z ≠ 0`.
example (p : EuclideanSpace ℂ (Fin 2)) (hp : p 1 ≠ 0) :
    DifferentiableAt ℂ (fun q : EuclideanSpace ℂ (Fin 2) ↦ -1 / q 1) p := by
  have hd : DifferentiableAt ℂ (fun q : EuclideanSpace ℂ (Fin 2) ↦ q 1) p :=
    (EuclideanSpace.proj (𝕜 := ℂ) (1 : Fin 2)).differentiableAt
  have h2 := (hd.inv hp).const_mul (-1 : ℂ)
  simpa [neg_div] using h2

example (w : ℂ) : (fun q : EuclideanSpace ℂ (Fin 2) ↦ -1 / q 1) !₂[0, w] = -1 / w := by
  simp

end MathlibExtTest.Analysis.Complex.SeveralVariables.PuncturedReciprocalObstruction
