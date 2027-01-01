/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.QuantumInformation.Finite.QuantumChernoffLowerBound
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Projection

open scoped BigOperators Matrix.Norms.L2Operator ComplexOrder
open WantedExt.QuantumInformation.QuantumChernoffLowerBoundWanted

-- On a singleton basis, always choosing the first state gives error 1/2 for every copy count.
example : (0 : EReal) ≤ Filter.liminf (fun n : ℕ =>
    ((1 / (n : ℝ) : ℝ) : EReal) * ENNReal.log (ENNReal.ofReal (1 / 2))) Filter.atTop := by
  let ρ : Matrix Unit Unit ℂ := 1
  have hρ : ρ.PosSemidef := Matrix.PosSemidef.one
  have htr : ρ.trace = 1 := by simp [ρ, Matrix.trace_one]
  have ht (n : ℕ) : (Matrix.of fun i j : Fin n → Unit => ∏ k, ρ (i k) (j k)) = 1 := by
    ext i j
    simp [ρ, Matrix.one_apply, Subsingleton.elim i j]
  have h := quantumChernoffLowerBound ρ ρ hρ hρ htr htr (fun _ => 0)
    (fun _ => ⟨zero_mul _, Matrix.isHermitian_zero⟩)
  simp only [zero_mul, sub_zero, one_mul, zero_add, ht] at h
  simpa [ρ, Matrix.trace_one] using h

variable {d : Type*} [Fintype d] [DecidableEq d]

-- At an interior power, orthogonal projections have zero overlap and hence log overlap ⊥.
example (P Q : Matrix d d ℂ) (hP : P.IsHermitian) (hQ : Q.IsHermitian)
    (hp : IsIdempotentElem P) (hq : IsIdempotentElem Q) (hpq : P * Q = 0) :
    ENNReal.log (ENNReal.ofReal (cfc (fun x : ℝ => x ^ (1 - (1 / 2 : ℝ))) P *
      cfc (fun x : ℝ => x ^ (1 / 2 : ℝ)) Q).trace.re) = ⊥ := by
  have halfPower (A : Matrix d d ℂ) (hA : A.IsHermitian) (ha : IsIdempotentElem A) :
      cfc (fun x : ℝ => x ^ (1 / 2 : ℝ)) A = A := by
    refine (cfc_congr (g := fun x : ℝ => x) ?_).trans (cfc_id' ℝ A hA.isSelfAdjoint)
    intro x hx
    have hx' := (isIdempotentElem_iff_spectrum_subset ℝ A hA.isSelfAdjoint).mp ha hx
    rcases Set.mem_insert_iff.mp hx' with rfl | hx'
    · norm_num
    · simp [Set.mem_singleton_iff.mp hx']
  rw [show 1 - (1 / 2 : ℝ) = 1 / 2 by norm_num, halfPower P hP hp, halfPower Q hQ hq, hpq]
  simp

-- At the endpoint, a zero eigenvalue raised to power zero must not discard its eigenspace.
example (ρ σ : Matrix d d ℂ) (hρ : ρ.PosSemidef) (hσ : σ.PosSemidef) (htr : ρ.trace = 1) :
    (cfc (fun x : ℝ => x ^ (1 - (0 : ℝ))) ρ * cfc (fun x : ℝ => x ^ (0 : ℝ)) σ).trace = 1 := by
  simpa [cfc_id' ℝ ρ hρ.isHermitian.isSelfAdjoint, cfc_const_one ℝ σ hσ.isHermitian.isSelfAdjoint]
    using htr
