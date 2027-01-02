/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.PopulationGenetics.TwoScaleSelectionLimit.Coordinates
public import Domains.Biology.PopulationGenetics.TwoScaleSelectionLimit.Conditional
public import Domains.Biology.PopulationGenetics.TwoScaleSelectionLimit.Compensator
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Passing the generator identity to a path law

The finite-dimensional test convergence is used once at each endpoint and once inside
the time integral. A uniform generator error estimate permits dominated convergence there.
-/

open MeasureTheory Set Filter Topology
open scoped NNReal
open WantedExt.Biology.TwoScaleSelectionFlemingViotWanted

noncomputable section

namespace Domains.Biology.PopulationGenetics.TwoScaleSelection

variable {Ω : ℕ → Type*} [∀ k, MeasurableSpace (Ω k)] {P : (k : ℕ) → ProbabilityMeasure (Ω k)}
    {m n : ℕ → ℕ+} {w σ ρ : ℝ} {μ : ProbabilityMeasure CPath}
    (e : (k : ℕ) → Evolution (m k) (n k) w σ ρ (P k : Measure (Ω k)))
    (h : FiniteLimit P (fun k t ω => empirical (m k) (n k) ((e k).X t ω)) μ)
    {F B : State → ℝ} (hf : Continuous F) (hb : Continuous B)
    (hg : ∀ ε > 0, ∀ᶠ k in atTop, ∀ x : Configuration (m k) (n k),
      |accelerated w σ ρ (fun y => F (empirical (m k) (n k) y)) x -
        B (empirical (m k) (n k) x)| ≤ ε)
    {ι : Type} [Finite ι] (τ : ι → ℝ≥0) (W : C(ι → State, ℝ))

private def prior (k : ℕ) (ω : Ω k) : ℝ :=
  W (fun i => empirical (m k) (n k) ((e k).X (τ i) ω))

private def rate (F : State → ℝ) (k : ℕ) (u : ℝ) (ω : Ω k) : ℝ :=
  accelerated w σ ρ (fun y => F (empirical (m k) (n k) y)) ((e k).X u ω)

private lemma prior_meas {s : ℝ≥0} (hτ : ∀ i, τ i ≤ s) (k : ℕ) :
    Measurable[(e k).past s] (prior e τ W k) := by
  have hcoord (i : ι) : Measurable[(e k).past s]
      (fun ω => empirical (m k) (n k) ((e k).X (τ i) ω)) :=
    (measurable_of_countable (empirical (m k) (n k))).comp
      (((e k).adapted (τ i)).mono ((e k).past.mono (NNReal.coe_le_coe.mpr (hτ i))) le_rfl)
  let _ : MeasurableSpace (Ω k) := (e k).past s
  exact W.continuous.measurable.comp (Measurable.of_eval hcoord)

include h hb hg in
private lemma weighted_limit {s : ℝ≥0} (hτ : ∀ i, τ i ≤ s) (u : ℝ) (hu : 0 ≤ u) :
    Tendsto (fun k => ∫ ω, prior e τ W k ω * rate e F k u ω ∂(P k : Measure (Ω k))) atTop
      (𝓝 (∫ p, W (fun i => p (τ i)) * B (p u.toNNReal) ∂(μ : Measure CPath))) := by
  have hl := h.weighted τ W hb u.toNNReal
  rw [Real.coe_toNNReal _ hu] at hl
  refine hl.congr_dist (Metric.tendsto_nhds.mpr fun ε hε => ?_)
  let δ := ε / (‖W‖ + 1)
  have hδ : 0 < δ := by unfold δ; positivity
  have he : ‖W‖ * δ < ε := by
    have heq : δ * (‖W‖ + 1) = ε := div_mul_cancel₀ ε (by positivity)
    rw [mul_comm, ← heq]
    exact mul_lt_mul_of_pos_left (lt_add_one _) hδ
  filter_upwards [hg δ hδ] with k hk
  have hm := (prior_meas e τ W hτ k).mono ((e k).past.le _) le_rfl
  have hi (H : Configuration (m k) (n k) → ℝ) :
      Integrable (fun ω => prior e τ W k ω * H ((e k).X u ω)) (P k : Measure (Ω k)) :=
    (integrable_config ((e k).measurable_at u) H).bdd_mul hm.aestronglyMeasurable
      (Eventually.of_forall fun _ => W.norm_coe_le_norm _)
  let D := fun x => B (empirical (m k) (n k) x)
  let A := accelerated w σ ρ (fun x => F (empirical (m k) (n k) x))
  change dist (dist (∫ ω, prior e τ W k ω * D ((e k).X u ω) ∂(P k : Measure (Ω k)))
    (∫ ω, prior e τ W k ω * A ((e k).X u ω) ∂(P k : Measure (Ω k)))) 0 < ε
  rw [Real.dist_eq, sub_zero, abs_of_nonneg dist_nonneg, dist_eq_norm, ← integral_sub (hi D) (hi A)]
  refine lt_of_le_of_lt (norm_integral_le_of_norm_le_const (C := ‖W‖ * δ) ?_) ?_
  · refine Eventually.of_forall fun ω => ?_
    rw [← mul_sub, norm_mul, norm_sub_rev, Real.norm_eq_abs]
    exact mul_le_mul (W.norm_coe_le_norm _) (hk _) (abs_nonneg _) (norm_nonneg _)
  · simpa using he

include h hb hg in
private lemma time_limit {s t : ℝ≥0} (hτ : ∀ i, τ i ≤ s) :
    Tendsto (fun k => ∫ u in Ioc (s : ℝ) t,
      ∫ ω, prior e τ W k ω * rate e F k u ω ∂(P k : Measure (Ω k))) atTop
      (𝓝 (∫ u in Ioc (s : ℝ) t, ∫ p, W (fun i => p (τ i)) * B (p u.toNNReal)
        ∂(μ : Measure CPath))) := by
  obtain ⟨K, hK⟩ := isCompact_univ.exists_bound_of_continuousOn hb.continuousOn
  refine tendsto_integral_filter_of_dominated_convergence (fun _ => ‖W‖ * (1 + K))
    (Eventually.of_forall fun k => ?_) ?_ (integrable_const _) ?_
  · have hm := (prior_meas e τ W hτ k).mono ((e k).past.le _) le_rfl
    have hrate : Measurable (Function.uncurry (rate e F k)) :=
      (measurable_of_countable (accelerated w σ ρ (fun y => F (empirical (m k) (n k) y)))).comp
        (e k).measurable
    have hj : StronglyMeasurable (Function.uncurry (fun u ω => prior e τ W k ω * rate e F k u ω)) :=
      ((hm.comp measurable_snd).mul hrate).stronglyMeasurable
    exact hj.integral_prod_right.aestronglyMeasurable
  · filter_upwards [hg 1 zero_lt_one] with k hk
    refine Eventually.of_forall fun u => ?_
    refine (norm_integral_le_of_norm_le_const (C := ‖W‖ * (1 + K)) ?_).trans_eq (by simp)
    refine Eventually.of_forall fun ω => ?_
    rw [norm_mul]
    refine mul_le_mul (W.norm_coe_le_norm _) ?_ (norm_nonneg _) (norm_nonneg _)
    let x := (e k).X u ω
    have hd : ‖rate e F k u ω - B (empirical (m k) (n k) x)‖ ≤ 1 := by
      rw [Real.norm_eq_abs]; exact hk x
    exact (norm_le_norm_sub_add _ _).trans (add_le_add hd (hK _ (mem_univ _)))
  · filter_upwards [ae_restrict_mem measurableSet_Ioc] with u hu
    exact weighted_limit e h hb hg τ W hτ u (s.property.trans hu.1.le)

include h hf hb hg in
/-- Suppose empirical finite-dimensional expectations converge to those of `μ`, and the
accelerated generators of the continuous state observable `F` approach the continuous
observable `B` uniformly over configurations. Then a continuous multiplier `W` of finitely
many evaluations up to `s` gives the integrated generator identity under `μ` for `s ≤ t`. -/
public theorem limit_generator {s t : ℝ≥0} (hτ : ∀ i, τ i ≤ s) (hst : s ≤ t) :
    (∫ p, W (fun i => p (τ i)) * F (p t) ∂(μ : Measure CPath)) -
      (∫ p, W (fun i => p (τ i)) * F (p s) ∂(μ : Measure CPath)) =
      ∫ u in Ioc (s : ℝ) t, ∫ p, W (fun i => p (τ i)) * B (p u.toNNReal) ∂(μ : Measure CPath) := by
  have ht := (h.weighted τ W hf t).sub (h.weighted τ W hf s)
  refine tendsto_nhds_unique (ht.congr' ?_) (time_limit e h hb hg τ W (t := t) hτ)
  refine Eventually.of_forall fun k => ?_
  exact (e k).weighted (fun y => F (empirical (m k) (n k) y)) s.property
    (NNReal.coe_le_coe.mpr hst) (prior_meas e τ W hτ k) (K := ‖W‖) fun ω => W.norm_coe_le_norm _

end Domains.Biology.PopulationGenetics.TwoScaleSelection
