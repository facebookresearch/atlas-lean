/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Probability.Statistics.MultivariateCLT

import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import MathlibExt.Probability.Statistics.MultivariateCLTCovarianceMatrix

/-! # Central limit theorem for multinomial proportions -/

open MeasureTheory Filter Finset Matrix
open scoped Real

namespace ProbabilityTheory

private theorem oneHot_apply {ι : Type*} [Fintype ι] [DecidableEq ι] (i j : ι) :
    (EuclideanSpace.basisFun ι ℝ i) j = (if i = j then 1 else 0) := by
  simp [EuclideanSpace.basisFun_apply, PiLp.single_apply, eq_comm]

/-- **Central limit theorem for multinomial proportions.** For independent identically distributed
categorical draws with masses `p`, the associated one-hot vector has mean `p` and covariance
`C = diagonal p - p pᵀ`. The centered empirical proportions multiplied by `√n` converge in
distribution to `multivariateGaussian 0 C`. The covariance is positive semidefinite and singular:
it annihilates the all-ones vector. A zero-probability category has the point mass at zero as its
limiting coordinate law. No category mass is required to be strictly positive.

See J. Brunner, *Random Vectors Part Two*, slides 23–25, for the reduced-coordinate version. -/
public theorem multinomial_proportions_clt {ι Ω : Type*} [Fintype ι] [DecidableEq ι]
    [MeasurableSpace ι] [DiscreteMeasurableSpace ι] [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] (Z : ℕ → Ω → ι) (p : ι → ℝ)
    (hpsum : ∑ i, p i = 1) (hprob : ∀ i, P.real {ω | Z 0 ω = i} = p i)
    (hindep : iIndepFun Z P) (hident : ∀ n, IdentDistrib (Z n) (Z 0) P P) :
    let X := fun n ω => EuclideanSpace.basisFun ι ℝ (Z n ω)
    let C := Matrix.diagonal p - Matrix.vecMulVec p p
    (∫ ω, X 0 ω ∂P) = WithLp.toLp 2 p ∧
      (∀ i j, cov[fun ω => (X 0 ω) i, fun ω => (X 0 ω) j; P] = C i j) ∧
      C.PosSemidef ∧ C *ᵥ 1 = 0 ∧ ¬IsUnit C ∧
      TendstoInDistribution
        (fun (n : ℕ) ω => √(n : ℝ) • ((n : ℝ)⁻¹ • ∑ k ∈ range n, X k ω - WithLp.toLp 2 p))
        atTop id (fun _ => P) (multivariateGaussian 0 C) ∧
      (∀ i, p i = 0 → (multivariateGaussian 0 C).map (fun x => x i) = Measure.dirac 0) := by
  intro X C
  have hhot : Measurable (EuclideanSpace.basisFun ι ℝ : ι → EuclideanSpace ℝ ι) :=
    Measurable.of_discrete
  have hidentX (n : ℕ) : IdentDistrib (X n) (X 0) P P := (hident n).comp hhot
  have hindepX : iIndepFun X P := hindep.comp _ (fun _ => hhot)
  have hX : MemLp (X 0) 2 P :=
    MemLp.of_bound (hidentX 0).aemeasurable_fst.aestronglyMeasurable 1
      (ae_of_all _ fun ω => ((EuclideanSpace.basisFun ι ℝ).norm_eq_one (Z 0 ω)).le)
  have hpLp := CDIS.memLp_two_coord_comp hX
  have hE (i : ι) : ∫ ω, (X 0 ω) i ∂P = p i := by
    have hcoord : (fun ω => (X 0 ω) i) = {ω | Z 0 ω = i}.indicator (1 : Ω → ℝ) := by
      funext ω
      simp only [X, oneHot_apply, Set.indicator_apply, Set.mem_ofPred_eq, Pi.one_apply]
    have hs : NullMeasurableSet {ω | Z 0 ω = i} P :=
      (hident 0).aemeasurable_fst.nullMeasurableSet_preimage (measurableSet_singleton i)
    rw [hcoord, integral_indicator₀ hs]
    simpa using hprob i
  have hmean : (∫ ω, X 0 ω ∂P) = WithLp.toLp 2 p := by
    ext i
    change EuclideanSpace.proj i (∫ ω, X 0 ω ∂P) = p i
    rw [← (EuclideanSpace.proj (𝕜 := ℝ) i).integral_comp_comm (hX.integrable one_le_two)]
    exact hE i
  have hcov (i j : ι) : cov[fun ω => (X 0 ω) i, fun ω => (X 0 ω) j; P] = C i j := by
    rw [covariance_eq_sub (hpLp i) (hpLp j), hE i, hE j]
    have hmul : (fun ω => (X 0 ω) i) * (fun ω => (X 0 ω) j) =
        if i = j then (fun ω => (X 0 ω) i) else 0 := by
      funext ω
      simp only [Pi.mul_apply, ite_apply, Pi.zero_apply, X, oneHot_apply]
      by_cases hi : Z 0 ω = i <;> simp [hi]
    rw [hmul]
    by_cases hij : i = j <;> simp [hij, hE, C, Matrix.vecMulVec_apply]
  have hmatrix : CDIS.covMatrix (fun i ω => X 0 ω i) P = C := Matrix.ext hcov
  have hpos : C.PosSemidef := hmatrix ▸ CDIS.covMatrix_posSemidef hpLp
  have hnull : C *ᵥ (1 : ι → ℝ) = 0 := by
    funext i
    simp only [mulVec, dotProduct, Pi.one_apply, mul_one, Pi.zero_apply, C, Matrix.sub_apply,
      Matrix.diagonal_apply, Matrix.vecMulVec_apply, sum_sub_distrib]
    rw [← Finset.mul_sum, hpsum, mul_one]
    simp
  have hsing : ¬IsUnit C := by
    intro hu
    have h10 : (1 : ι → ℝ) = 0 := Matrix.mulVec_injective_iff_isUnit.mpr hu (by simpa using hnull)
    have hzero : (∑ i, p i) = 0 := by
      apply sum_eq_zero
      intro i _
      have hi : (1 : ℝ) = 0 := congrFun h10 i
      exact (one_ne_zero hi).elim
    exact one_ne_zero (hpsum.symm.trans hzero)
  refine ⟨hmean, hcov, hpos, hnull, hsing, ?_, ?_⟩
  · have hclt := CDIS.tendstoInDistribution_multivariate_clt hX hindepX hidentX HasLaw.id
    rw [hmatrix, hmean] at hclt
    refine hclt.congr (fun n => ae_of_all _ fun ω => ?_) EventuallyEq.rfl
    simp only [smul_sub, smul_smul]
    rw [← div_eq_mul_inv, Real.sqrt_div_self, inv_mul_eq_div, Real.div_sqrt]
  · intro i hi
    have he := (measurePreserving_eval_multivariateGaussian (μ := 0) hpos (i := i)).map_eq
    simpa [C, Matrix.diagonal_apply, Matrix.vecMulVec_apply, hi, gaussianReal_zero_var] using he

end ProbabilityTheory
