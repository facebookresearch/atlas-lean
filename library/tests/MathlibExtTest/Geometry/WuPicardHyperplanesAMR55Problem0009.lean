/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.LinearAlgebra.Matrix.Block
import MathlibExt.Geometry.WuPicardHyperplanesAMR55Problem0009

open Complex MathlibExt.Geometry.WuPicardHyperplanesAMR55Problem0009Wanted

/-- Omitting `n + 1` hyperplanes does not force degeneracy: the coordinates of
`z ↦ (1, exp z₁, …, exp zₙ)` have no zeros, and its homogeneous Jacobian determinant is
`exp z₁ ⋯ exp zₙ`. -/
example (n : ℕ) (z : Fin n → ℂ) :
    (liftJacobianMatrix (fun z => Fin.cons 1 fun j => exp (z j)) z).det = ∏ j, exp (z j) := by
  have hF : HasFDerivAt (fun z : Fin n → ℂ => (Fin.cons 1 fun j => exp (z j) : Fin (n + 1) → ℂ))
      (.pi (Fin.cons 0 fun j => exp (z j) • .proj j : Fin (n + 1) → (Fin n → ℂ) →L[ℂ] ℂ)) z := by
    refine hasFDerivAt_pi.2 (Fin.cases ?_ fun j => ?_)
    · exact hasFDerivAt_const _ _
    · exact (hasFDerivAt_apply j z).cexp
  rw [Matrix.det_of_isLowerTriangular, Fin.prod_univ_succ]
  · simp [liftJacobianMatrix, hF.fderiv]
  · intro i j (hij : i < j)
    induction j using Fin.cases with
    | zero => exact absurd hij (Fin.not_lt_zero i)
    | succ j =>
      induction i using Fin.cases with
      | zero => simp [liftJacobianMatrix, hF.fderiv]
      | succ i => simp [liftJacobianMatrix, hF.fderiv, (Fin.succ_lt_succ_iff.1 hij).ne]

/-- The hypotheses are satisfiable by a nonconstant map: `(exp z₀, -exp z₀, 1)` maps `ℂ²` to `ℙ²`
and omits the four lines `x₀ = 0`, `x₁ = 0`, `x₂ = 0` and `x₀ + x₁ + x₂ = 0`, which are in general
position. -/
example (z : Fin 2 → ℂ) :
    (liftJacobianMatrix (fun z => ![exp (z 0), -exp (z 0), 1]) z).det = 0 := by
  refine noNondegenerateMapOmittingHyperplanes_holds 2 (by norm_num)
    ![.proj 0, .proj 1, .proj 2, .proj 0 + .proj 1 + .proj 2] ?_ _ ?_ ?_ z
  · intro s hs
    obtain ⟨m, hm⟩ : ∃ m, m ∉ s := by
      by_contra! h
      simp [Finset.eq_univ_iff_forall.2 h] at hs
    refine linearIndepOn_finset_iff.2 fun c hc i hi => ?_
    set d : Fin 4 → ℂ := fun k => if k ∈ s then c k else 0 with hd
    have hsum : ∀ w, ∑ k, d k * (![.proj 0, .proj 1, .proj 2, .proj 0 + .proj 1 + .proj 2] :
        Fin 4 → Module.Dual ℂ (Fin 3 → ℂ)) k w = 0 := fun w => by
      simpa [hd, ite_mul, Finset.sum_ite_mem] using congr($hc w)
    have h0 := hsum (Pi.single 0 1)
    have h1 := hsum (Pi.single 1 1)
    have h2 := hsum (Pi.single 2 1)
    simp [Fin.sum_univ_four] at h0 h1 h2
    have hm' : d m = 0 := ite_eq_right hm
    rw [show c i = d i from (ite_eq_left hi).symm]
    fin_cases m <;> fin_cases i <;> simp_all
  · refine differentiable_pi.2 fun i => ?_
    fin_cases i <;> dsimp <;> fun_prop
  · intro z i
    fin_cases i <;> simp
