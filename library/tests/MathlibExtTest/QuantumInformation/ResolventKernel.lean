/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.QuantumInformation.ResolventKernel
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

/-!
# Tests for the resolvent kernel

These examples apply `Matrix.resolventKernel_variational` to a singular diagonal
operator, a positive-definite diagonal operator, and noncommuting positive
semidefinite matrices with a positive-definite second matrix.

## Main results

* `MathlibExtTest.QuantumInformation.ResolventKernel.singular_attainment`
* `MathlibExtTest.QuantumInformation.ResolventKernel.positive_definite_inverse`
* `MathlibExtTest.QuantumInformation.ResolventKernel.noncommuting_kernel`

M. B. Ruskai, "Another short and elementary proof of strong subadditivity of
quantum entropy", Reports on Mathematical Physics 60(1):1–12 (2007), Section 2.1,
Section 2.2, statement (II), and Section 2.4, equations (16)–(17).
-/

noncomputable section

open Matrix
open scoped BigOperators ComplexOrder

namespace MathlibExtTest.QuantumInformation.ResolventKernel

private abbrev Mat := Matrix (Fin 2) (Fin 2) ℂ

private def rhoS : Mat := diagonal ![1, 0]
private def sigmaS : Mat := diagonal ![2, 0]
private def rhoD : Mat := diagonal ![1, 2]
private def sigmaD : Mat := diagonal ![3, 4]
private def maximizerD : Mat := diagonal ![1 / 5, 1 / 4]

private theorem rhoS_psd : rhoS.PosSemidef := by
  rw [rhoS, posSemidef_diagonal_iff]
  intro i
  fin_cases i <;> norm_num

private theorem sigmaS_psd : sigmaS.PosSemidef := by
  rw [sigmaS, posSemidef_diagonal_iff]
  intro i
  fin_cases i <;> norm_num

private theorem rhoD_psd : rhoD.PosSemidef := by
  rw [rhoD, posSemidef_diagonal_iff]
  intro i
  fin_cases i <;> norm_num

private theorem sigmaD_pd : sigmaD.PosDef := by
  rw [sigmaD, posDef_diagonal_iff]
  intro i
  fin_cases i <;> norm_num

private theorem singular_kernel : resolventKernel rhoS sigmaS 1 = 1 / 3 := by
  let b := EuclideanSpace.basisFun (Fin 2) ℂ
  have hu (j : Fin 2) : rhoS *ᵥ ⇑(b j) = (![1, 0] : Fin 2 → ℝ) j • ⇑(b j) := by
    ext k
    fin_cases j <;> fin_cases k <;>
      norm_num [b, rhoS, EuclideanSpace.basisFun_apply, Matrix.mulVec,
        dotProduct, Fin.sum_univ_two, PiLp.single_apply, Pi.single_apply, Complex.real_smul]
  have hv (i : Fin 2) : sigmaS *ᵥ ⇑(b i) = (![2, 0] : Fin 2 → ℝ) i • ⇑(b i) := by
    ext k
    fin_cases i <;> fin_cases k <;>
      norm_num [b, sigmaS, EuclideanSpace.basisFun_apply, Matrix.mulVec,
        dotProduct, Fin.sum_univ_two, PiLp.single_apply, Pi.single_apply, Complex.real_smul]
  have h := (Matrix.resolventKernel_variational rhoS sigmaS 1 rhoS_psd sigmaS_psd
    (by norm_num)).2.1 b b ![1, 0] ![2, 0] hu hv
  have hk := h.2.2.2.2.2
  norm_num [b, Fin.sum_univ_two, EuclideanSpace.basisFun_apply,
    EuclideanSpace.inner_single_left, PiLp.single_apply] at hk
  exact hk

/-- `MathlibExtTest.QuantumInformation.ResolventKernel.singular_attainment` tests
attainment with both positive and zero operator eigenvalues. -/
private theorem singular_attainment :
    IsGreatest (Set.range fun X => resolventObjective rhoS sigmaS X 1) (1 / 3) ∧
    resolventOperator rhoS sigmaS 1 (single 1 1 1) = 0 ∧
    trace ((single 1 1 (1 : ℂ))ᴴ * rhoS) = 0 := by
  refine ⟨?_, ?_, ?_⟩
  · rw [← singular_kernel]
    exact (Matrix.resolventKernel_variational rhoS sigmaS 1 rhoS_psd sigmaS_psd
      (by norm_num)).1
  · ext i j
    fin_cases i <;> fin_cases j <;>
      norm_num [resolventOperator, rhoS, sigmaS, Matrix.mul_apply,
        Fin.sum_univ_two, Matrix.single, Matrix.diagonal_apply]
  · norm_num [rhoS, trace, Matrix.mul_apply, Fin.sum_univ_two,
      Matrix.single, Matrix.diagonal_apply, Matrix.conjTranspose_apply]

/-- `MathlibExtTest.QuantumInformation.ResolventKernel.positive_definite_inverse`
tests the inverse maximizer and kernel for positive-definite diagonal matrices. -/
private theorem positive_definite_inverse : ∃ e : Mat ≃ₗ[ℂ] Mat,
    e.toLinearMap = resolventOperator rhoD sigmaD 2 ∧
    e.symm rhoD = maximizerD ∧
    resolventObjective rhoD sigmaD (e.symm rhoD) 2 = 7 / 10 ∧
    resolventKernel rhoD sigmaD 2 = 7 / 10 := by
  obtain ⟨e, he, hmax, htrace⟩ :=
    (Matrix.resolventKernel_variational rhoD sigmaD 2 rhoD_psd sigmaD_pd.posSemidef
      (by norm_num)).2.2 sigmaD_pd
  have hA : resolventOperator rhoD sigmaD 2 maximizerD = rhoD := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      norm_num [resolventOperator, rhoD, sigmaD, maximizerD,
        Matrix.mul_apply, Fin.sum_univ_two, Matrix.diagonal_apply]
  have hx : e.symm rhoD = maximizerD := by
    apply e.injective
    rw [e.apply_symm_apply]
    have h : e maximizerD = rhoD := by simpa only [← he, LinearEquiv.coe_coe] using hA
    exact h.symm
  have hk : resolventKernel rhoD sigmaD 2 = 7 / 10 := by
    have h := congrArg Complex.re htrace
    rw [hx] at h
    norm_num [rhoD, maximizerD, trace, Matrix.mul_apply, Fin.sum_univ_two,
      Matrix.diagonal_apply] at h
    exact h.symm
  exact ⟨e, he, hx, hk ▸ hmax, hk⟩

private def sigmaN : Mat := 1 + vecMulVec ![1, 1] (star (![1, 1] : Fin 2 → ℂ))
private def maximizerN : Mat := !![3 / 8, 0; -(1 / 8), 0]

private theorem sigmaN_pd : sigmaN.PosDef :=
  Matrix.PosDef.one.add_posSemidef (posSemidef_vecMulVec_self_star (![1, 1] : Fin 2 → ℂ))

/-- `MathlibExtTest.QuantumInformation.ResolventKernel.noncommuting_kernel` tests
the inverse characterization on noncommuting matrices. -/
private theorem noncommuting_kernel : rhoS * sigmaN ≠ sigmaN * rhoS ∧
    resolventKernel rhoS sigmaN 1 = 3 / 8 ∧
    resolventObjective rhoS sigmaN maximizerN 1 = 3 / 8 := by
  obtain ⟨e, he, hmax, htrace⟩ :=
    (Matrix.resolventKernel_variational rhoS sigmaN 1 rhoS_psd sigmaN_pd.posSemidef
      (by norm_num)).2.2 sigmaN_pd
  have hA : resolventOperator rhoS sigmaN 1 maximizerN = rhoS := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      norm_num [resolventOperator, rhoS, sigmaN, maximizerN, Matrix.mul_apply,
        Fin.sum_univ_two, Matrix.diagonal_apply, Matrix.vecMulVec, Matrix.vecMul, dotProduct]
  have hx : e.symm rhoS = maximizerN := by
    apply e.injective
    rw [e.apply_symm_apply]
    have h : e maximizerN = rhoS := by simpa only [← he, LinearEquiv.coe_coe] using hA
    exact h.symm
  have hk : resolventKernel rhoS sigmaN 1 = 3 / 8 := by
    have h := congrArg Complex.re htrace
    rw [hx] at h
    norm_num [rhoS, maximizerN, trace, Matrix.mul_apply, Fin.sum_univ_two,
      Matrix.diagonal_apply] at h
    exact h.symm
  refine ⟨?_, hk, ?_⟩
  · intro h
    have hc := congrArg (fun M : Mat => M 0 1) h
    norm_num [rhoS, sigmaN, Matrix.mul_apply, Fin.sum_univ_two,
      Matrix.diagonal_apply, Matrix.vecMulVec] at hc
  · simpa only [hx, hk] using hmax

end MathlibExtTest.QuantumInformation.ResolventKernel
