/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Economics.NonparametricSimultaneousEquations
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Probability.Distributions.Gaussian.Real
import Mathlib.Tactic.FunProp

/-! # Tests for the nonparametric simultaneous equations model -/

namespace DomainsTest.Economics.NonparametricSimultaneousEquations

open MeasureTheory MetaMathlibExt ProbabilityTheory
open Domains.Economics.NonparametricSimultaneousEquations

variable {G K : ℕ}

-- The Jacobian matrix of the identity map is the identity matrix.
private theorem jacobianMatrix_id (y : Fin G → ℝ) :
    jacobianMatrix (fun y' : Fin G → ℝ => y') y = 1 := by
  have h : (fun y' : Fin G → ℝ => y') = fun y' => (1 : Matrix (Fin G) (Fin G) ℝ).mulVec y' := by
    funext y'
    simp
  rw [h, jacobianMatrix_fun_mulVec]

-- The structural function `r(y, x) = y`.
private noncomputable def fstStructural : StructuralFunction G K where
  toFun := Prod.fst
  contDiff := contDiff_fst
  bijective := fun _ => Function.bijective_id
  det_pos := fun y _ => by
    change 0 < (jacobianMatrix (fun y' : Fin G → ℝ => y') y).det
    rw [jacobianMatrix_id, Matrix.det_one]
    exact one_pos

-- The reduced form of `r(y, x) = y` is `(x, u) ↦ u`.
example (x : Fin K → ℝ) (u : Fin G → ℝ) :
    (fstStructural : StructuralFunction G K).reducedForm (x, u) = u :=
  (StructuralFunction.reducedForm_eq_iff _ x u u).mpr rfl

-- `A` vanishes when `r̃ = r`.
example (r : StructuralFunction G K) (y : Fin G → ℝ) (x : Fin K → ℝ) : matrixA r r y x = 0 := by
  rw [matrixA_def, Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr (r.det_pos y x).ne'),
    Matrix.one_mul, sub_self]

-- `b` vanishes when `r̃ = r`.
example (r : StructuralFunction G K) (y : Fin G → ℝ) (x : Fin K → ℝ) : vectorB r r y x = 0 := by
  rw [vectorB_def]
  simp only [sub_self, neg_zero, Matrix.zero_mul, zero_add]
  rfl

-- Observational equivalence is reflexive.
example (fX : ExogenousDensity K) (p : StructuralFunction G K × UnobservableDensity G) :
    ObservationallyEquivalent fX p p :=
  (observationallyEquivalent_iff fX p p).mpr fun _ _ => rfl

-- An identified pair equals every pair observationally equivalent to it.
example (fX : ExogenousDensity K) (p q : StructuralFunction G K × UnobservableDensity G)
    (hp : IsIdentified fX p) (hq : ObservationallyEquivalent fX q p) : q = p :=
  (isIdentified_iff fX p).mp hp q hq

-- The standard normal density on `ℝ¹`.
private noncomputable def stdNormal (u : Fin 1 → ℝ) : ℝ := gaussianPDFReal 0 1 (u 0)

private theorem stdNormal_pos (u : Fin 1 → ℝ) : 0 < stdNormal u :=
  gaussianPDFReal_pos 0 1 (u 0) one_ne_zero

private theorem contDiff_stdNormal : ContDiff ℝ 1 stdNormal := by
  unfold stdNormal
  simp only [gaussianPDFReal]
  fun_prop

private theorem integral_stdNormal : ∫ u, stdNormal u = 1 := by
  rw [← integral_gaussianPDFReal_eq_one 0 one_ne_zero,
    ← (volume_preserving_funUnique (Fin 1) ℝ).integral_comp']
  rfl

-- The standard normal density lies in `Φ`.
private noncomputable def stdNormalUnobservable : UnobservableDensity 1 where
  toFun := stdNormal
  contDiff := contDiff_stdNormal
  pos := stdNormal_pos
  integral_eq_one := integral_stdNormal

-- The standard normal density is a density of the exogenous variable.
private noncomputable def stdNormalExogenous : ExogenousDensity 1 where
  toFun := stdNormal
  continuous := contDiff_stdNormal.continuous
  nonneg := fun u => (stdNormal_pos u).le
  integral_eq_one := integral_stdNormal
  support_eq_univ := Set.eq_univ_of_forall fun u => (stdNormal_pos u).ne'

-- With `r(y, x) = y` and the standard normal density, the generated density is the product of
-- standard normal densities.
example (y x : Fin 1 → ℝ) :
    generatedDensity stdNormalExogenous (fstStructural, stdNormalUnobservable) (y, x) =
      stdNormal y * stdNormal x := by
  rw [generatedDensity_def]
  change stdNormal y * (jacobianMatrix (fun y' : Fin 1 → ℝ => y') y).det * stdNormal x = _
  rw [jacobianMatrix_id, Matrix.det_one, mul_one]

end DomainsTest.Economics.NonparametricSimultaneousEquations
