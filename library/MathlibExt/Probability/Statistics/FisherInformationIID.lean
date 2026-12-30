/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.Probability.Moments.Variance
import MathlibExt.MeasureTheory.Measure.PiWithDensity
public import MathlibExt.Probability.Statistics.FisherInformation
public import MathlibExt.Probability.Statistics.MLEAsymptoticNormality

/-!
# Fisher information adds over iid observations

For a one-parameter family with per-observation information `I(θ)`, the joint n-sample
family (product dominating measure, product density) has information `n • I(θ)`. The
score mean-zero interface `hmean` is discharged at integration by L7-14
`integral_score_mean_zero`, whose conclusion is byte-identical to the interface up to
the renaming `θ₀ ↦ θ`.

## References

* H. Cramér, *Mathematical Methods of Statistics* (1946), ch. 32.
* C. R. Rao, "Information and the accuracy attainable in the estimation of statistical
  parameters", Bull. Calcutta Math. Soc. 37 (1945) 81–91.
* E. L. Lehmann and G. Casella, *Theory of Point Estimation*, 2nd ed. (1998), ch. 2.

Source: iid additivity is the finite-product score computation from that
Fisher-information/score framework (joint score = sum of per-observation scores;
diagonal second moments give `I(θ)`; cross terms vanish by independence at mean-zero
score). This Lean proof adds the `hS_int`/`hS2_int` regularity hypotheses (score and
score-squared integrability), which the textbook computation takes for granted. The
closely adapted formal context is exactly the imported Atlas declarations
`FisherInformation.fisherInformation`/`lawOf` and
`MLEAsymptoticNormality.score`/`integral_score_sq`; no external formalization was
adapted.
-/

@[expose] public section

namespace MathlibExt.Probability.Statistics.FisherInformation

open MeasureTheory Filter Topology MathlibExt.Probability.Statistics.MLEAsymptoticNormality
open ProbabilityTheory

/-- The dominating measure is σ-finite: `ν = lawOf.withDensity (ofReal p)⁻¹` with a
finite-everywhere density, and the law is σ-finite as a probability measure. -/
private theorem sigmaFinite_of_lawOf {𝓧 : Type*} [MeasurableSpace 𝓧]
    {ν : Measure 𝓧} {p : ℝ → 𝓧 → ℝ} {θ : ℝ}
    (hp_pos : ∀ x, 0 < p θ x) (hp_meas : Measurable (p θ))
    (hnorm : IsProbabilityMeasure (lawOf ν p θ)) :
    SigmaFinite ν := by
  have := hnorm
  have hmeas : Measurable (fun x => ENNReal.ofReal (p θ x)) := hp_meas.ennreal_ofReal
  have hne0 : ∀ᵐ x ∂ν, (ENNReal.ofReal (p θ x)) ≠ 0 :=
    Filter.Eventually.of_forall fun x => (ENNReal.ofReal_pos.mpr (hp_pos x)).ne'
  have hnetop : ∀ᵐ x ∂ν, (ENNReal.ofReal (p θ x)) ≠ ⊤ :=
    Filter.Eventually.of_forall fun x => ENNReal.ofReal_lt_top.ne
  have hν : ν = (lawOf ν p θ).withDensity (fun x => (ENNReal.ofReal (p θ x))⁻¹) := by
    have h := MeasureTheory.withDensity_inv_same (μ := ν)
      (f := fun x => ENNReal.ofReal (p θ x)) hmeas hne0 hnetop
    change ν = (ν.withDensity fun x => ENNReal.ofReal (p θ x)).withDensity _
    exact h.symm
  rw [hν]
  exact MeasureTheory.SigmaFinite.withDensity_of_ne_top' fun x hcon =>
    (ENNReal.ofReal_pos.mpr (hp_pos x)).ne' (ENNReal.inv_eq_top.mp hcon)

/-- The joint density is positive. -/
private theorem joint_pos (n : ℕ) {𝓧 : Type*}
    {p : ℝ → 𝓧 → ℝ} {θ : ℝ}
    (hp_pos : ∀ x, 0 < p θ x) (x : Fin n → 𝓧) :
    0 < ∏ i, p θ (x i) :=
  Finset.prod_pos fun i _ => hp_pos (x i)

/-- The joint density is measurable. -/
private theorem joint_meas (n : ℕ) {𝓧 : Type*} [MeasurableSpace 𝓧]
    {p : ℝ → 𝓧 → ℝ} {θ : ℝ}
    (hp_meas : Measurable (p θ)) :
    Measurable (fun x : Fin n → 𝓧 => ∏ i, p θ (x i)) :=
  Finset.measurable_prod _ fun i _ => hp_meas.comp (measurable_pi_apply i)

/-- The joint density is differentiable in `θ`. -/
private theorem joint_diff (n : ℕ) {𝓧 : Type*}
    {p : ℝ → 𝓧 → ℝ} {θ : ℝ}
    (hp_diff : ∀ x, DifferentiableAt ℝ (fun t => p t x) θ) (x : Fin n → 𝓧) :
    DifferentiableAt ℝ (fun t => ∏ i, p t (x i)) θ := by
  have h2 := DifferentiableAt.finsetProd (u := (Finset.univ : Finset (Fin n)))
    (f := fun i t => p t (x i)) (fun i _ => hp_diff (x i))
  have hfun : (fun t => ∏ i, p t (x i)) = (∏ i, fun t => p t (x i)) := by
    funext t
    show (∏ i, p t (x i)) = _
    rw [Finset.prod_apply]
  rw [hfun]
  exact h2

/-- The joint score is the sum of the per-observation scores. -/
private theorem joint_score_eq_sum (n : ℕ) {𝓧 : Type*}
    {p : ℝ → 𝓧 → ℝ} {θ : ℝ}
    (hp_pos : ∀ x, 0 < p θ x)
    (hp_diff : ∀ x, DifferentiableAt ℝ (fun t => p t x) θ) (x : Fin n → 𝓧) :
    score (fun θ' x => ∏ i, p θ' (x i)) θ x
      = ∑ i, score p θ (x i) := by
  have hev : ∀ᶠ t in 𝓝 θ, ∀ i, 0 < p t (x i) := by
    rw [Filter.eventually_all]
    intro i
    exact Tendsto.eventually_const_lt (hp_pos (x i)) (hp_diff (x i)).continuousAt
  have heq : (fun t => Real.log (∏ i, p t (x i)))
      =ᶠ[𝓝 θ] (fun t => ∑ i, Real.log (p t (x i))) :=
    hev.mono fun t ht => Real.log_prod (fun i _ => (ht i).ne')
  have hderiv := Filter.EventuallyEq.deriv_eq heq
  have hsum : deriv (fun t => ∑ i, Real.log (p t (x i))) θ
      = ∑ i, deriv (fun t => Real.log (p t (x i))) θ := by
    have h := deriv_sum (u := (Finset.univ : Finset (Fin n)))
      (A := fun i t => Real.log (p t (x i))) (x := θ)
      (fun i _ => ((hp_diff (x i)).log (hp_pos (x i)).ne'))
    have hfun : (fun t => ∑ i, Real.log (p t (x i)))
        = (∑ i, fun t => Real.log (p t (x i))) := by
      funext t
      show (∑ i, Real.log (p t (x i))) = _
      rw [Finset.sum_apply]
    rw [hfun]
    exact h
  change deriv (fun t => Real.log (∏ i, p t (x i))) θ = ∑ i, score p θ (x i)
  rw [hderiv, hsum]
  rfl

/-- **Fisher information adds over iid observations.** The joint n-sample information is
`n` times the single-observation information. The score mean-zero interface is discharged
at integration by `integral_score_mean_zero` (L7-14).
Source: Cramér (1946), ch. 32; Rao (1945); Lehmann & Casella (1998), ch. 2; see the
module References. The `hS_int`/`hS2_int` hypotheses are this formalization's added
regularity. -/
theorem fisherInformation_iid (n : ℕ) {𝓧 : Type*} [MeasurableSpace 𝓧]
    {ν : Measure 𝓧} {p : ℝ → 𝓧 → ℝ} {θ : ℝ}
    (hp_pos : ∀ x, 0 < p θ x) (hp_meas : Measurable (p θ))
    (hp_diff : ∀ x, DifferentiableAt ℝ (fun t => p t x) θ)
    (hnorm : IsProbabilityMeasure (lawOf ν p θ))
    (hmean : ∫ x, MathlibExt.Probability.Statistics.MLEAsymptoticNormality.score p θ x
      ∂lawOf ν p θ = 0)
    (hS_int : Integrable
      (MathlibExt.Probability.Statistics.MLEAsymptoticNormality.score p θ)
      (lawOf ν p θ))
    (hS2_int : Integrable
      (fun x => (MathlibExt.Probability.Statistics.MLEAsymptoticNormality.score p θ x) ^ 2)
      (lawOf ν p θ)) :
    fisherInformation (Measure.pi fun _ : Fin n => ν)
        (fun θ' x => ∏ i, p θ' (x i)) θ
      = n * fisherInformation ν p θ := by
  -- The joint density gives exactly the product of the one-observation laws.
  have : SigmaFinite ν := sigmaFinite_of_lawOf hp_pos hp_meas hnorm
  let μ : Fin n → Measure 𝓧 := fun _ => lawOf ν p θ
  have : ∀ i, IsProbabilityMeasure (μ i) := fun _ => hnorm
  have hpi : lawOf (Measure.pi fun _ : Fin n => ν) (fun θ' x => ∏ i, p θ' (x i)) θ =
      Measure.pi μ := by
    unfold μ lawOf
    rw [Measure.pi_withDensity (μ := fun _ : Fin n => ν)
      (f := fun _ x => ENNReal.ofReal (p θ x)) (fun _ => hp_meas.ennreal_ofReal)]
    congr 1
    funext x
    exact ENNReal.ofReal_prod_of_nonneg fun i _ => (hp_pos (x i)).le
  -- With centered scores the second moment of the sum is its variance.
  let X (i : Fin n) (x : Fin n → 𝓧) := score p θ (x i)
  have hX (i : Fin n) : Integrable (X i) (Measure.pi μ) :=
    integrable_comp_eval (μ := μ) (i := i) hS_int
  have hzero : ∫ x, (∑ i, X i) x ∂Measure.pi μ = 0 := by
    simp only [Finset.sum_apply]
    rw [integral_finsetSum _ fun i _ => hX i]
    exact Finset.sum_eq_zero fun i _ =>
      (integral_comp_eval (μ := μ) (i := i) hS_int.aestronglyMeasurable).trans hmean
  have hscore : variance (score p θ) (lawOf ν p θ) = fisherInformation ν p θ :=
    (variance_of_integral_eq_zero hS_int.aemeasurable hmean).trans
      (integral_score_sq hp_pos hp_meas hp_diff)
  have hL2 := (memLp_two_iff_integrable_sq hS_int.aestronglyMeasurable).2 hS2_int
  have hvar := variance_sum_pi (μ := μ) (X := fun _ => score p θ) (fun _ => hL2)
  have hsum := integrable_finsetSum' Finset.univ fun i _ => hX i
  rw [variance_of_integral_eq_zero hsum.aemeasurable hzero] at hvar
  rw [← integral_score_sq (p := fun θ' (x : Fin n → 𝓧) => ∏ i, p θ' (x i))
    (joint_pos n hp_pos) (joint_meas n hp_meas) (joint_diff n hp_diff), hpi]
  simpa only [Finset.sum_apply, X, μ, joint_score_eq_sum n hp_pos hp_diff, hscore,
    Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] using hvar

end MathlibExt.Probability.Statistics.FisherInformation
