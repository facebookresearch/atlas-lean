/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Domains.Biology.StatisticalGenetics.DDxPRSPosterior

/-!
# Tests for DDx-PRS configuration and diagnostic posteriors

`DomainsTest.Biology.StatisticalGenetics.DDxPRSPosterior.diagnostic_weight` derives
unnormalized diagnostic weights from
`WantedExt.Biology.DDxPRSPosteriorWanted.ddx_prs_posterior`.
The concrete examples distinguish all four configurations of two disorders and assign threshold
equality to the case side.

## Reference

W. J. Peyrot, G. Panagiotaropoulou, L. M. Olde Loohuis et al., "Distinguishing different
psychiatric disorders using DDx-PRS", Nature Genetics (2026),
https://doi.org/10.1038/s41588-026-02684-x, Results, "Overview of methods", Equation (1),
and Methods, "DDx-PRS method", steps 1–4 and Equation (2).
-/

@[expose] public section

namespace DomainsTest.Biology.StatisticalGenetics.DDxPRSPosterior

open MeasureTheory ProbabilityTheory Matrix
open WantedExt.Biology.DDxPRSPosteriorWanted
open MathlibExt.Biology.StatisticalGenetics.LDScoreLiability
open MathlibExt.Biology.StatisticalGenetics.GenomicPrediction
open MathlibExt.Probability.FiniteProbability
open scoped ENNReal BigOperators

example : configuration (n := 2) ![0, 1] (WithLp.toLp 2 ![-1, 0]) = ![false, false] := by
  ext k
  fin_cases k <;> norm_num [configuration]

example : configuration (n := 2) ![0, 1] (WithLp.toLp 2 ![0, 0]) = ![true, false] := by
  ext k
  fin_cases k <;> norm_num [configuration]

example : configuration (n := 2) ![0, 1] (WithLp.toLp 2 ![-1, 1]) = ![false, true] := by
  ext k
  fin_cases k <;> norm_num [configuration]

example : configuration (n := 2) ![0, 1] (WithLp.toLp 2 ![0, 1]) = ![true, true] := by
  ext k
  fin_cases k <;> norm_num [configuration]

example : diagnosticPosterior (n := 2) (fun c => c 0) (fun c =>
    ((if c 0 then (if c 1 then 3 / 10 else 1 / 5)
      else (if c 1 then 2 / 5 else 1 / 10) : NNReal) : ℝ≥0∞)) true =
      ((1 / 2 : NNReal) : ℝ≥0∞) := by
  unfold diagnosticPosterior
  rw [← (finTwoArrowEquiv Bool).symm.sum_comp]
  norm_num [Fintype.sum_prod_type, Fintype.sum_bool, finTwoArrowEquiv, ← ENNReal.coe_add]

example : diagnosticPosterior (n := 2) (fun c => c 0) (fun c =>
    ((if c 0 then (if c 1 then 3 / 10 else 1 / 5)
      else (if c 1 then 2 / 5 else 1 / 10) : NNReal) : ℝ≥0∞)) false =
      ((1 / 2 : NNReal) : ℝ≥0∞) := by
  unfold diagnosticPosterior
  rw [← (finTwoArrowEquiv Bool).symm.sum_comp]
  norm_num [Fintype.sum_prod_type, Fintype.sum_bool, finTwoArrowEquiv, ← ENNReal.coe_add]

/-- `DomainsTest.Biology.StatisticalGenetics.DDxPRSPosterior.diagnostic_weight` identifies
posterior diagnostic probability times evidence with its unnormalized configuration weights,
almost everywhere under the observation law, under all hypotheses of
`WantedExt.Biology.DDxPRSPosteriorWanted.ddx_prs_posterior`. -/
theorem diagnostic_weight {n r M pool : ℕ} (hn : 0 < n) (hr : 0 < r)
    {D Ω : Type*} [Fintype D] [DecidableEq D] [MeasurableSpace Ω]
    (training : Measure Ω) (cross : Fin n → Fin n → CrossTraitModel training pool M)
    (t P : Fin n → ℝ) (hP : ∀ k, 0 < P k ∧ P k < 1)
    (N : Fin n → ℕ) (ld χ : Fin n → Fin M → ℝ)
    (rG : Matrix (Fin n) (Fin n) ℝ)
    (transform : Fin n → ℝ → ℝ → ℝ → ℝ)
    (refRaw : Fin r → Fin n → ℝ) (raw : Fin n → ℝ)
    (liabilityCov : (Fin n → ℝ) → Matrix (Fin n) (Fin n) ℝ →
      Matrix (Fin n) (Fin n) ℝ)
    (liabilityScoreCov : (Fin n → ℝ) → Matrix (Fin n) (Fin n) ℝ →
      Matrix (Fin n) (Fin n) ℝ → Matrix (Fin n) (Fin n) ℝ)
    (m : EuclideanSpace ℝ (Fin n ⊕ Fin n))
    (V : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℝ) (hV : V.PosDef)
    (classify : (Fin n → Bool) → D) (clinical : D → ℝ≥0∞)
    (hclinical : ∑ d, clinical d = 1)
    (κ : Kernel (Fin n → Bool) (EuclideanSpace ℝ (Fin n))) [IsMarkovKernel κ]
    (hκ : ∀ c, κ c = (cond (multivariateGaussian m V) (jointRegion t c)).map scores)
    (hstandard : ∀ k, m (Sum.inl k) = 0 ∧ V (Sum.inl k) (Sum.inl k) = 1)
    (hcross : ∀ k l, (cross k l).rhoG = rG k l *
      Real.sqrt (liabilityH2Hat (t k) (P k) (N k) M (ld k) (χ k)) *
      Real.sqrt (liabilityH2Hat (t l) (P l) (N l) M (ld l) (χ l)))
    (hblocks :
      let h2 := fun k => liabilityH2Hat (t k) (P k) (N k) M (ld k) (χ k);
      let R := referenceCovariance
        (fun i => liabilityScores transform (fun k => prevalence (t k)) P (refRaw i));
      (∀ k l, V (Sum.inl k) (Sum.inl l) = liabilityCov h2 rG k l) ∧
      (∀ k l, V (Sum.inr k) (Sum.inr l) = R k l) ∧
      (∀ k, m (Sum.inr k) = sampleMean (fun i =>
        liabilityScores transform (fun l => prevalence (t l)) P (refRaw i) k)) ∧
      (∀ k l, V (Sum.inl k) (Sum.inr l) = liabilityScoreCov h2 rG R k l))
    (hregions : ∀ c, 0 < (multivariateGaussian m V) (jointRegion t c))
    (hcategories : ∀ d, 0 < (multivariateGaussian m V) (diagnosticRegion t classify d)) :
    let G := multivariateGaussian m V;
    let p := configurationPrior t classify clinical G;
    let q := configurationLikelihood t m V;
    let prior := ∑ c, (p c).toNNReal • Measure.dirac c;
    ∀ᵐ s ∂(κ ∘ₘ prior), ∀ d,
      (κ†prior) s {c | classify c = d} * evidence p q s =
        ∑ c, if classify c = d then q c s * p c else 0 := by
  classical
  obtain ⟨_, _, _, _, _, _, _, _, _, _, hpost, _, hdiag, _⟩ :=
    ddx_prs_posterior hn hr training cross t P hP N ld χ rG transform refRaw raw
      liabilityCov liabilityScoreCov m V hV classify clinical hclinical κ hκ hstandard
      hcross hblocks hregions hcategories
  filter_upwards [hpost, hdiag] with s hs hd d
  rw [hd d, diagnosticPosterior, Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro c _
  by_cases hc : classify c = d
  · simp only [hc, ite_true, configurationPosterior]
    exact ENNReal.div_mul_cancel hs.1.ne' hs.2.1.ne
  · simp [hc]

end DomainsTest.Biology.StatisticalGenetics.DDxPRSPosterior
