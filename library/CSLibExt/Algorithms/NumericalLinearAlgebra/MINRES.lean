/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Algorithms.NumericalLinearAlgebra.GMRES
import Mathlib.Analysis.Matrix.Order

/-!
# Relative residual bound for MINRES on a positive definite system

For a real symmetric matrix, MINRES minimizes the same residual on the same Krylov space as
GMRES. In the positive definite case, use the square root of the matrix to transfer the CG
energy-error estimate to this Euclidean residual. This does not identify the two iterates.
-/

@[expose] public section

open Matrix WithLp MathlibExt.LinearAlgebra.Matrix.ConjugateGradient
open Cslib.MachineLearning.LeastSquares
open scoped MatrixOrder

namespace Cslib.Algorithms.NumericalLinearAlgebra.GMRES

variable {n : ℕ} {A S : Matrix (Fin n) (Fin n) ℝ}

private lemma map_krylov (h : Commute S A) (b : Fin n → ℝ) (m : ℕ) :
    (krylov A b m).map S.mulVecLin = krylov A (S *ᵥ b) m := by
  rw [krylov, krylov, Submodule.map_span, ← Set.range_comp]
  apply congrArg (Submodule.span ℝ)
  apply congrArg Set.range
  funext j
  change S *ᵥ ((A ^ (j : ℕ)) *ᵥ b) = (A ^ (j : ℕ)) *ᵥ (S *ᵥ b)
  rw [mulVec_mulVec, mulVec_mulVec, (h.pow_right _).eq]

private lemma energyNorm_sq_factor (hS : S.IsSymm) (hA : S * S = A) (z : Fin n → ℝ) :
    energyNorm A z = ‖toLp 2 (S *ᵥ z)‖ := by
  have hrow : z ᵥ* S = S *ᵥ z := by simpa only [hS.eq] using vecMul_transpose S z
  rw [energyNorm, ← hA, ← mulVec_mulVec, dotProduct_mulVec, hrow]
  rw [← Real.sqrt_sq (norm_nonneg (toLp 2 (S *ᵥ z)))]
  congr 1
  rw [EuclideanSpace.real_norm_sq_eq]
  simp only [dotProduct, pow_two]

/-- **Relative residual bound for MINRES on a positive definite system.** Let $A$ be a real
symmetric positive definite matrix of order $n\ge 1$ and $b\ne 0$. At step $m\ge 0$, let $x_m$
minimize $\|b-Ax\|_2$ over the span of $b,Ab,\ldots,A^{m-1}b$, starting from zero; at step
zero the space is $\{0\}$. With $\kappa=\lambda_{\max}(A)/\lambda_{\min}(A)$, its residual
satisfies $\|b-Ax_m\|_2/\|b\|_2\le 2((\sqrt\kappa-1)/(\sqrt\kappa+1))^m$.
The exponent-zero factor is one, including when $\kappa=1$.

Source: R. Barrett et al., *Templates for the Solution of Linear Systems: Building Blocks for
Iterative Methods*, 2nd ed., SIAM (1994), §2.3.2, pp. 15–16, for MINRES residual minimization
(https://www.netlib.org/templates/templates.pdf). The factor-$2$ bound in §2.3.1, equation
(2.12), p. 14, is for the CG energy error. The exact MINRES relative residual bound is derived
here. -/
theorem minres_relativeResidual_le_condNum (hn : 0 < n) (hA : A.PosDef) {b x : Fin n → ℝ}
    (hb : b ≠ 0) {m : ℕ} (hx : IsGMRESIterate A b 0 m x) :
    ‖toLp 2 (b - A *ᵥ x)‖ / ‖toLp 2 b‖ ≤
      2 * ((Real.sqrt (condNum hA) - 1) / (Real.sqrt (condNum hA) + 1)) ^ m := by
  let S := CFC.sqrt A
  have hS : S.IsSymm := (CFC.sqrt_nonneg A).posSemidef.isHermitian.isSymm
  have hsq : S * S = A := by simpa [S, pow_two] using CFC.sq_sqrt A hA.posSemidef.nonneg
  have hcomm : Commute S A := by rw [← hsq]; exact (Commute.refl S).mul_right (.refl S)
  -- Choose u with S u = b. Then A u = S b, the auxiliary CG system.
  obtain ⟨v, hv⟩ := mulVec_surjective_iff_isUnit.mpr hA.isUnit b
  let u := S *ᵥ v
  have hu : S *ᵥ u = b := by simpa only [u, mulVec_mulVec, hsq] using hv
  have hAu : A *ᵥ u = S *ᵥ b := by
    calc
      A *ᵥ u = S *ᵥ (S *ᵥ u) := by rw [mulVec_mulVec u S S, hsq]
      _ = S *ᵥ b := by rw [hu]
  let y := (iterate A (S *ᵥ b) 0 m).x
  have hy : y ∈ krylov A (S *ᵥ b) m := by
    simpa [y] using iterate_x_sub_mem_krylov A (S *ᵥ b) 0 m
  rw [← map_krylov hcomm] at hy
  obtain ⟨z, hz, hSz⟩ := hy
  change S *ᵥ z = y at hSz
  -- The MINRES residual cannot exceed the residual of this comparison vector z.
  have hres : ‖toLp 2 (b - A *ᵥ x)‖ ≤ ‖toLp 2 (b - A *ᵥ z)‖ := by
    rw [← sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)]
    simpa only [rss, dotProduct, ← pow_two, EuclideanSpace.real_norm_sq_eq, PiLp.toLp_apply] using
      hx.2 z (by simpa using hz)
  have herr : energyNorm A (y - u) = ‖toLp 2 (b - A *ᵥ z)‖ := by
    rw [energyNorm_sq_factor hS hsq, mulVec_sub, ← hSz, mulVec_mulVec, hsq, hu]
    simpa only [WithLp.toLp_sub] using
      norm_sub_rev (toLp 2 (A *ᵥ z)) (toLp 2 b)
  have hstart : energyNorm A (0 - u) = ‖toLp 2 b‖ := by
    rw [energyNorm_sq_factor hS hsq, zero_sub, mulVec_neg, hu]
    exact norm_neg _
  have hcg := energyNorm_iterate_sub_le_condNum hn hA hAu 0 m
  change energyNorm A (y - u) ≤ _ at hcg
  rw [herr, hstart] at hcg
  apply (div_le_iff₀ (norm_pos_iff.mpr ?_)).mpr (hres.trans hcg)
  simpa using hb

end Cslib.Algorithms.NumericalLinearAlgebra.GMRES
