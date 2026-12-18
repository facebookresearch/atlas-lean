/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import PhyslibExt.QuantumInfo.QutritFourierBell
import Mathlib.Tactic.NormNum.RealSqrt

noncomputable section

open QutritBell Matrix Complex Finset
open scoped Matrix Kronecker

namespace FourierBellExamples

-- The all-zero local response attains two, but a setting-independent uniform table scores zero.
example : cglmp (localTable (ProbDistribution.constant (0, 0, 0, 0))) = 2 ∧
    cglmp (fun _ _ _ _ ↦ (1 / 9 : ℝ)) = 0 := by
  exact ⟨(local_bound (ProbDistribution.constant (0, 0, 0, 0))).2, by norm_num [cglmp]⟩

-- Bob’s two pre-Fourier phases at input 1 have opposite imaginary signs for output 0.
example : (fourierGate true false).val 0 1 = (Real.sqrt 3 : ℂ)⁻¹ *
      (((Real.sqrt 3 : ℂ) + I) / 2) ∧
    (fourierGate true true).val 0 1 = (Real.sqrt 3 : ℂ)⁻¹ *
      Complex.exp ((11 : ℂ) * (((Real.pi / 6 : ℝ) : ℂ) * I)) := by
  constructor
  · norm_num [fourierGate]
  · exact fourier_phases true true 0 1

-- The second off-diagonal block couples 10 to 21; the basis vector 02 is isolated.
example : bellOperator (1, 0) (2, 1) = ((2 * Real.sqrt 3 / 3 : ℝ) : ℂ) ∧
    bellOperator (0, 2) (1, 0) = 0 ∧ bellOperator (0, 0) (2, 2) = 2 := by
  have off := bell_blocks 2 2; have diag := bell_blocks 0 0
  exact ⟨congrFun₂ off 0 1, congrFun₂ off 2 0, congrFun₂ diag 0 2⟩

/-- The normalized odd combination of the endpoints of the diagonal sector. -/
private def oddPair : Ket (Fin 3 × Fin 3) where
  vec k := if k = (0, 0) then (Real.sqrt 2 : ℂ)⁻¹ else
    if k = (2, 2) then -(Real.sqrt 2 : ℂ)⁻¹ else 0
  normalized' := by norm_num [Fintype.sum_prod_type, Fin.sum_univ_three, inv_pow, Real.sq_sqrt]

-- The odd endpoint combination realizes the negative eigenvalue -2 rather than the maximum.
example : cglmp (bornTable (MState.pure oddPair)) = -2 := by
  rw [(born_score _).2]
  change ((bellOperator * vecMulVec oddPair.vec (star oddPair.vec)).trace).re = _
  rw [Matrix.mul_vecMulVec, Matrix.trace_vecMulVec]
  have h := bell_blocks 0 0
  have e₀ : bellOperator (0, 0) (0, 0) = 0 := congrFun₂ h 0 0
  have e₁ : bellOperator (2, 2) (2, 2) = 0 := congrFun₂ h 2 2
  have e₂ : bellOperator (0, 0) (2, 2) = 2 := congrFun₂ h 0 2
  have e₃ : bellOperator (2, 2) (0, 0) = 2 := congrFun₂ h 2 0
  norm_num [oddPair, dotProduct, Matrix.mulVec, Fintype.sum_prod_type, Fin.sum_univ_three,
    e₀, e₁, e₂, e₃, Complex.mul_re, Complex.mul_im]
  ring_nf; norm_num [inv_pow, Real.sq_sqrt]

end FourierBellExamples
