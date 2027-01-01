/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.PopulationGenetics.TwoScaleSelectionLimit.Law

/-!
# Weighted equations for an arbitrary solution

The scalar martingale tests of a solution give corrected first and second moments. The
second moment uses the reverse direction of the square correction identity.
-/

open MeasureTheory Set Filter Topology
open scoped NNReal
open WantedExt.Biology.TwoScaleSelectionFlemingViotWanted

noncomputable section

namespace Domains.Biology.PopulationGenetics.TwoScaleSelection

variable {μ : Measure CPath} [IsProbabilityMeasure μ] {ℱ : Filtration ℝ≥0 (borel CPath)}
    {F B V : State → ℝ}

/-- The two raw generator martingales for a single observable `F` with drift `B` and
variance rate `V`, with all three functions continuous. -/
public structure Scalar (μ : Measure CPath) (ℱ : Filtration ℝ≥0 (borel CPath))
    (F B V : State → ℝ) : Prop where
  /-- Continuity of the observation on the state space. -/
  value : Continuous F
  /-- Continuity of its drift. -/
  drift : Continuous B
  /-- Continuity of its variance rate. -/
  rate : Continuous V
  /-- The drift-corrected first moment is a martingale. -/
  first : Martingale (corrected F B) ℱ μ
  /-- The second moment corrected by `2 F B + V` is a martingale. -/
  second : Martingale (corrected (fun x => F x ^ 2) (fun x => 2 * F x * B x + V x)) ℱ μ

/-- Every solution has one filtration adapting the coordinates for which every `C²` test on
`[0,1]` yields the two raw generator martingales with the specified drift and variance rate. -/
public theorem scalar_of_law {w θ σ ρ : ℝ} {ν : State} {P : ProbabilityMeasure CPath}
    (h : IsFlemingViotLaw w θ σ ρ ν P) :
    ∃ ℱ : Filtration ℝ≥0 (borel CPath), StronglyAdapted ℱ (fun t (p : CPath) => p t) ∧
      ∀ f : ℝ → ℝ, ContDiffOn ℝ 2 f (Icc 0 1) →
        Scalar P.toMeasure ℱ (pairing f) (drift w θ σ ρ f) (varianceRate w θ f) := by
  obtain ⟨ℱ, ha, ht⟩ := h.2
  refine ⟨ℱ, ha, fun f hf => ?_⟩
  obtain ⟨hM, _, hS, _⟩ := ht f hf
  have he : compensated w θ σ ρ ν f = fun t p =>
      corrected (pairing f) (drift w θ σ ρ f) t p - pairing f ν :=
    funext fun t => funext (compensated_eq w θ σ ρ ν hf t)
  rw [he] at hM
  rw [he, bracket_eq] at hS
  have h₁ : Martingale (corrected (pairing f) (drift w θ σ ρ f)) ℱ (P : Measure CPath) := by
    have hh := hM.add (martingale_const ℱ (P : Measure CPath) (pairing f ν))
    convert hh using 1
    funext t p
    exact (sub_add_cancel _ _).symm
  have hc := continuous_pairing hf.continuousOn
  have hb := continuous_drift w θ σ ρ hf
  have hv := continuous_varianceRate w θ hf.continuousOn
  refine ⟨hc, hb, hv, h₁, (corrected_square_iff hc hb ha h₁ hv).mpr ?_⟩
  have hh := (hS.add (h₁.smul (2 * pairing f ν))).sub
    (martingale_const ℱ (P : Measure CPath) (pairing f ν ^ 2))
  convert hh using 1
  funext t p
  simp only [Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  ring

/-- A raw generator martingale for a continuous state test and continuous drift under a
probability measure yields the weighted identity for all bounded past multipliers. -/
public theorem weighted_identity (hf : Continuous F) (hb : Continuous B)
    (h : Martingale (corrected F B) ℱ μ) {s t : ℝ≥0} (hst : s ≤ t)
    {W : CPath → ℝ} (hw : Measurable[ℱ s] W) {K : ℝ} (hK : ∀ p, ‖W p‖ ≤ K) :
    (∫ p, W p * (F (p t) - F (p s)) ∂μ) =
      ∫ u in Ioc (s : ℝ) t, ∫ p, W p * B (p u.toNNReal) ∂μ := by
  have hm := hw.mono (ℱ.le s) le_rfl
  have he := martingale_weight h hst hw (((h.integrable t).sub (h.integrable s)).bdd_mul
    hm.aestronglyMeasurable (Eventually.of_forall hK))
  have hi : Integrable (fun p => W p * (F (p t) - F (p s))) μ :=
    ((state_integrable hf t).sub (state_integrable hf s)).bdd_mul hm.aestronglyMeasurable
      (Eventually.of_forall hK)
  have hj : Integrable (fun p => W p * (action B t p - action B s p)) μ :=
    ((action_integrable hb t).sub (action_integrable hb s)).bdd_mul hm.aestronglyMeasurable
      (Eventually.of_forall hK)
  rw [← weighted_action hb hst hm hK, ← sub_eq_zero, ← integral_sub hi hj, ← he]
  exact integral_congr_ae (Eventually.of_forall fun p => by simp only [corrected]; ring)

private lemma weighted_estimate (hf : Continuous F) (hb : Continuous B)
    (h : Martingale (corrected F B) ℱ μ) {s t : ℝ≥0} (hst : s ≤ t)
    {A : Set CPath} (hA : MeasurableSet[ℱ s] A) {W : CPath → ℝ} (hw : Measurable[ℱ s] W)
    {K D : ℝ} (hK : ∀ p, ‖W p‖ ≤ K) (hD : ∀ x, ‖B x‖ ≤ D) :
    |∫ p in A, W p * (F (p t) - F (p s)) ∂μ| ≤ K * D * ((t : ℝ) - s) * μ.real A := by
  have hw' (p) : ‖A.indicator W p‖ ≤ K := (norm_indicator_le_norm_self W p).trans (hK p)
  rw [← integral_indicator (ℱ.le s _ hA)]
  simp_rw [indicator_mul_left]
  rw [weighted_identity hf hb h hst (hw.indicator hA) hw', ← Real.norm_eq_abs]
  have hu (u : ℝ) : ‖∫ p, A.indicator W p * B (p u.toNNReal) ∂μ‖ ≤ K * D * μ.real A := by
    have heq : (fun p : CPath => A.indicator W p * B (p u.toNNReal)) =
        A.indicator (fun p => W p * B (p u.toNNReal)) := by
      funext p
      exact (indicator_mul_left A W (fun p => B (p u.toNNReal))).symm
    rw [heq, integral_indicator (ℱ.le s _ hA)]
    have hbound (p : CPath) : ‖W p * B (p u.toNNReal)‖ ≤ K * D := by
      rw [norm_mul]
      exact mul_le_mul (hK p) (hD _) (norm_nonneg _) ((norm_nonneg _).trans (hK p))
    simpa using norm_integral_le_of_norm_le_const (μ := μ.restrict A) (Eventually.of_forall hbound)
  refine (norm_integral_le_of_norm_le_const (Eventually.of_forall hu)).trans_eq ?_
  rw [measureReal_restrict_apply_univ, Real.volume_real_Ioc,
    max_eq_left (sub_nonneg.mpr (NNReal.coe_le_coe.mpr hst))]
  ring

/-- For an adapted coordinate process and a scalar test satisfying the raw martingale
identities under a probability law, one positive constant bounds the conditional second
moment of its increment per unit time on every past event. -/
public theorem Scalar.conditional_square (h : Scalar μ ℱ F B V)
    (ha : StronglyAdapted ℱ (fun t (p : CPath) => p t)) :
    ∃ C : ℝ, 0 < C ∧ ∀ s t : ℝ≥0, s ≤ t → ∀ A, MeasurableSet[ℱ s] A →
      (∫ p in A, (F (p t) - F (p s)) ^ 2 ∂μ) ≤ C * ((t : ℝ) - s) * μ.real A := by
  let G := fun x => 2 * F x * B x + V x
  have hg : Continuous G := ((continuous_const.mul h.value).mul h.drift).add h.rate
  obtain ⟨K, hK⟩ := isCompact_univ.exists_bound_of_continuousOn h.value.continuousOn
  obtain ⟨D, hD⟩ := isCompact_univ.exists_bound_of_continuousOn h.drift.continuousOn
  obtain ⟨R, hR⟩ := isCompact_univ.exists_bound_of_continuousOn hg.continuousOn
  refine ⟨1 + |R| + 2 * |K| * |D|, by positivity, ?_⟩
  intro s t hst A hA
  have h₁ := weighted_estimate h.value h.drift h.first hst hA (W := fun p => F (p s))
    (h.value.comp_stronglyMeasurable (ha s)).measurable
    (fun _ => (hK _ (mem_univ _)).trans (le_abs_self _))
    (fun _ => (hD _ (mem_univ _)).trans (le_abs_self _))
  have h₂ := weighted_estimate (h.value.pow 2) hg h.second hst hA (W := fun _ => 1)
    measurable_const (K := 1) (fun _ => by simp)
    (fun _ => (hR _ (mem_univ _)).trans (le_abs_self _))
  have hi (u) := state_integrable (μ := μ.restrict A) h.value u
  have hi' (u) := state_integrable (μ := μ.restrict A) (h.value.pow 2) u
  have hj := ((hi t).sub (hi s)).bdd_mul
    (h.value.measurable.comp (ContinuousMap.measurable_eval s)).aestronglyMeasurable
    (Eventually.of_forall (fun _ => hK _ (mem_univ _)))
  have he (p : CPath) : (F (p t) - F (p s)) ^ 2 =
      (F (p t) ^ 2 - F (p s) ^ 2) - 2 * (F (p s) * (F (p t) - F (p s))) := by ring
  simp_rw [he]
  rw [integral_sub (f := fun p : CPath => F (p t) ^ 2 - F (p s) ^ 2)
    (g := fun p : CPath => 2 * (F (p s) * (F (p t) - F (p s))))
    ((hi' t).sub (hi' s)) (hj.const_mul 2), integral_const_mul]
  simp only [one_mul, Pi.pow_apply] at h₂
  linarith only [(abs_le.mp h₁).1, (abs_le.mp h₂).2,
    mul_nonneg (sub_nonneg.mpr (NNReal.coe_le_coe.mpr hst)) (measureReal_nonneg (μ := μ) (s := A))]

end Domains.Biology.PopulationGenetics.TwoScaleSelection
