/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.Analysis.Complex.SeveralVariables.CauchyRiemannCoordinates

/-!
# Tests for the coordinate Cauchy–Riemann equations

A holomorphic monomial satisfies the equations; the conjugate of a coordinate is real linear but
fails them, so it is not holomorphic; for `n = 0` the test reduces to real continuous
differentiability.
-/

open Complex ComplexConjugate Set

-- The monomial `z₀ z₁` on `ℂ²` is holomorphic, so its barred coordinate derivatives vanish.
example (x : Fin 2 → ℂ) (j : Fin 2) :
    barDerivAlong (fun z : Fin 2 → ℂ => z 0 * z 1) (Pi.single j 1) x = 0 :=
  ((differentiableOn_iff_contDiffOn_and_barDerivAlong_eq_zero isOpen_univ).1
    (by fun_prop)).2 x (mem_univ x) j

/-- The conjugate of the coordinate of `ℂ¹`, as a real linear map. -/
private noncomputable def conjCoord : (Fin 1 → ℂ) →L[ℝ] ℂ :=
  conjCLE.toContinuousLinearMap.comp
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 1 => ℂ) 0)

private theorem conjCoord_apply (z : Fin 1 → ℂ) : conjCoord z = conj (z 0) := rfl

/-- The barred coordinate derivative of `z ↦ conj z₀` is `1` everywhere. -/
private theorem barDerivAlong_conjCoord (x : Fin 1 → ℂ) :
    barDerivAlong conjCoord (Pi.single 0 1) x = 1 := by
  rw [barDerivAlong, ContinuousLinearMap.fderiv]
  simp only [conjCoord_apply, Pi.smul_apply, Pi.single_eq_same, smul_eq_mul, mul_one, map_one,
    conj_I]
  ring_nf
  rw [I_sq]
  norm_num

-- `z ↦ conj z₀` is continuously differentiable over `ℝ` but not holomorphic.
example : ContDiffOn ℝ 1 conjCoord univ ∧ ¬ DifferentiableOn ℂ conjCoord univ := by
  refine ⟨conjCoord.contDiff.contDiffOn, fun h => ?_⟩
  have := ((differentiableOn_iff_contDiffOn_and_barDerivAlong_eq_zero isOpen_univ).1 h).2 0
    (mem_univ 0) 0
  rw [barDerivAlong_conjCoord] at this
  exact one_ne_zero this

-- For `n = 0` there are no coordinate equations.
example (f : (Fin 0 → ℂ) → ℂ) (U : Set (Fin 0 → ℂ)) (hU : IsOpen U) :
    DifferentiableOn ℂ f U ↔ ContDiffOn ℝ 1 f U := by
  simpa using differentiableOn_iff_contDiffOn_and_barDerivAlong_eq_zero hU (f := f)
