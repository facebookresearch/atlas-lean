/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.StatisticalGenetics.GREMLREML
public import Domains.Biology.StatisticalGenetics.RareVariantInference.BurdenSKAT
import MathlibExt.InformationTheory.LinearGaussianAllLawConverse

/-!
# Single-component moment estimation of heritability

The full quadratic estimator is unbiased under the single-component covariance model.
The relationship-matrix quadratic form has a weighted chi-square law under the standard
Gaussian null and agrees with the SKAT score for the same kernel.
-/

open Matrix MeasureTheory ProbabilityTheory WithLp
open MathlibExt.Biology.StatisticalGenetics.GREMLREML (gremlCov)
open MathlibExt.Biology.StatisticalGenetics.BurdenSKAT
open MathlibExt.InformationTheory.LinearGaussianAllLawConverse (integral_outputQuadratic_eq_trace)
open MathlibExt.InformationTheory.VectorGaussianKernelKL (integrable_quad)

namespace MathlibExt.Biology.StatisticalGenetics

/-- For a positive semidefinite real relationship matrix $R$ of trace $n$, the denominator
$D = \operatorname{tr}(R^2)-n$ is positive exactly when $R \ne I$. In that case, for any
centred phenotype law with finite second moment and covariance $hR+(1-h)I$, the full
moment estimator $y^\top(R-I)y/D$ is integrable and has mean $h$. Here $h$ denotes the
genetic variance on the unit average variance scale. No Gaussian assumption is needed for
this conclusion.

Even if $R=I$, under the standard Gaussian null the law of $y^\top R y$ is that of a sum
of independent one-degree-of-freedom chi-squares weighted by the nonnegative eigenvalues
of $R$ in decreasing order. For every representation $R=G\operatorname{diag}(w)G^\top$,
this quadratic form is the SKAT statistic with weights $w$, identity null covariance and
no covariates. Empty dimension gives the zero statistic and no positive denominator.

Source: [J. Zhu et al., *Leveraging ancestral recombination graphs for scalable mixed-model
analysis of complex traits* (STAR Methods, Equations 2–4)][zhu2026arg] (not read; unverified). -/
public theorem singleComponentMomentHeritability {n : ℕ} {R : Matrix (Fin n) (Fin n) ℝ}
    (hR : R.PosSemidef) (htr : R.trace = n) :
    let D := (R ^ 2).trace - n
    let estimate := fun y : EuclideanSpace ℝ (Fin n) => (ofLp y ⬝ᵥ (R - 1) *ᵥ ofLp y) / D
    let T := fun y : EuclideanSpace ℝ (Fin n) => ofLp y ⬝ᵥ R *ᵥ ofLp y
    let ev := hR.isHermitian.eigenvalues
    let lam := ev ∘ Tuple.sortDesc ev
    (0 < D ↔ R ≠ 1) ∧
    (0 < D → ∀ (μ : Measure (EuclideanSpace ℝ (Fin n))) [IsProbabilityMeasure μ] (h : ℝ),
      MemLp id 2 μ → (∫ y, y ∂μ) = 0 →
      (∀ i j, cov[fun y => y i, fun y => y j; μ] = gremlCov R (h, 1 - h) i j) →
      Integrable estimate μ ∧ (∫ y, estimate y ∂μ) = h) ∧
    (Antitone lam ∧ (∀ i, 0 ≤ lam i) ∧
      (stdGaussian (EuclideanSpace ℝ (Fin n))).map T = weightedChiSq lam) ∧
    (∀ (m : ℕ) (G : Matrix (Fin n) (Fin m) ℝ) (w : Fin m → ℝ), R = skatKernel G w →
      ∀ y, T y = skatQ (0 : Matrix (Fin n) (Fin 0) ℝ) 1 G w (ofLp y)) := by
  intro D estimate T ev lam
  refine ⟨?_, ?_, ⟨Tuple.antitone_sortDesc ev, fun i => hR.eigenvalues_nonneg _, ?_⟩, ?_⟩
  · -- The denominator is the squared Frobenius distance from the identity.
    have hd : D = ((R - 1)ᴴ * (R - 1)).trace := by
      rw [conjTranspose_sub, hR.isHermitian.eq, conjTranspose_one]
      simp [D, sq, Matrix.sub_mul, Matrix.mul_sub, trace_sub, htr]
    rw [hd, lt_iff_le_and_ne, and_iff_right (posSemidef_conjTranspose_mul_self _).trace_nonneg,
      ne_comm, Ne, trace_conjTranspose_mul_self_eq_zero_iff, sub_eq_zero]
  · intro hd μ _ h hμ hm hc
    refine ⟨(integrable_quad hμ (R - 1)).div_const D, ?_⟩
    have hq := integral_outputQuadratic_eq_trace (1 : Matrix (Fin n) (Fin n) ℝ) (R - 1)
      μ hμ hm hc
    have hid (y : EuclideanSpace ℝ (Fin n)) :
        toEuclideanLin (1 : Matrix (Fin n) (Fin n) ℝ) y = y := by
      apply ofLp_injective
      exact one_mulVec _
    simp only [hid, sub_zero, transpose_one, one_mul, mul_one] at hq
    unfold estimate
    rw [integral_div, hq, div_eq_iff hd.ne']
    simp [D, gremlCov, Matrix.mul_add, Matrix.sub_mul, trace_add, trace_smul, trace_sub, htr, sq]
  · let e := Tuple.sortDesc ev
    have hlaw := stdGaussian_map_inner_eq_weightedChiSq R
      (hR.isHermitian.eigenvectorBasis.reindex e.symm) lam (by
        intro i
        rw [OrthonormalBasis.reindex_apply, Equiv.symm_symm]
        exact hR.isHermitian.mulVec_eigenvectorBasis (e i))
    rw [← hlaw]
    congr 1
    funext y
    rw [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct_comm]
    rfl
  · intro m G w hG y
    simp [T, hG, skatQ_eq, projP]

end MathlibExt.Biology.StatisticalGenetics
