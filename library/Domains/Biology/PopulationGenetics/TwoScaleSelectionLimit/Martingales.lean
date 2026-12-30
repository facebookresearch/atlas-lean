/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.PopulationGenetics.TwoScaleSelectionLimit.Identification
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Martingale identification on the canonical space

Test the increments against continuous functions of finitely many past evaluations. The
conditional generator formula identifies their expectations, and the cylinder criterion
then applies to the natural filtration.
-/

open MeasureTheory Set Filter Topology
open scoped NNReal
open WantedExt.Biology.TwoScaleSelectionFlemingViotWanted

noncomputable section

namespace Domains.Biology.PopulationGenetics.TwoScaleSelection

variable {F B : State → ℝ} {s t : ℝ≥0}

/-- The state observation `F` with its integrated rate `B` subtracted. -/
@[expose] public def corrected (F B : State → ℝ) (t : ℝ≥0) (p : CPath) := F (p t) - action B t p

/-- For a continuous state test at a fixed time, compactness and `Integrable.of_bound`
give integrability under any finite path measure. -/
public lemma state_integrable {μ : Measure CPath} [IsFiniteMeasure μ]
    (hf : Continuous F) (t : ℝ≥0) :
    Integrable (fun p : CPath => F (p t)) μ := by
  obtain ⟨K, hK⟩ := isCompact_univ.exists_bound_of_continuousOn hf.continuousOn
  exact Integrable.of_bound
    (hf.measurable.comp (ContinuousMap.measurable_eval t)).aestronglyMeasurable
    K (Eventually.of_forall fun p => hK _ (mem_univ _))

/-- With continuous state observables and a finite path measure, the corrected observation
at every fixed nonnegative time is integrable. -/
public lemma corrected_integrable {μ : Measure CPath} [IsFiniteMeasure μ] (hf : Continuous F)
    (hb : Continuous B) (t : ℝ≥0) : Integrable (corrected F B t) μ :=
  (state_integrable hf t).sub (action_integrable hb t)

/-- For a continuous observable `B`, a bounded measurable multiplier `W`, and a finite
path measure, integrate the weighted action increment over `s ≤ t` in either order. -/
public lemma weighted_action {μ : Measure CPath} [IsFiniteMeasure μ] (hb : Continuous B)
    (hst : s ≤ t) {W : CPath → ℝ} {K : ℝ} (hw : Measurable W) (hk : ∀ p, ‖W p‖ ≤ K) :
    (∫ p, W p * (action B t p - action B s p) ∂μ) =
      ∫ u in Ioc (s : ℝ) t, ∫ p, W p * B (p u.toNNReal) ∂μ := by
  obtain ⟨D, hD⟩ := isCompact_univ.exists_bound_of_continuousOn hb.continuousOn
  let H := fun u : ℝ => fun p : CPath => W p * B (p u.toNNReal)
  have hm : Measurable (Function.uncurry H) :=
    measurable_uncurry_of_continuous_of_measurable
      (fun p => continuous_const.mul (hb.comp (p.continuous.comp continuous_real_toNNReal)))
      (fun u => hw.mul (hb.measurable.comp (ContinuousMap.measurable_eval _)))
  have hi : Integrable (Function.uncurry H)
      ((volume.restrict (Ioc (s : ℝ) t)).prod μ) := by
    refine Integrable.of_bound hm.aestronglyMeasurable (K * D) (Eventually.of_forall ?_)
    rintro ⟨u, p⟩
    simp only [H, Function.uncurry_apply_pair, norm_mul]
    exact mul_le_mul (hk p) (hD _ (mem_univ _)) (norm_nonneg _) ((norm_nonneg _).trans (hk p))
  change _ = ∫ u in Ioc (s : ℝ) t, ∫ p, H u p ∂μ
  rw [integral_integral_swap hi]
  refine integral_congr_ae (Eventually.of_forall fun p => ?_)
  dsimp only [H]
  rw [action_sub hb hst, ← integral_const_mul]

private lemma corrected_pairing {μ : Measure CPath} [IsFiniteMeasure μ] (hf : Continuous F)
    (hb : Continuous B) (hst : s ≤ t) {W : CPath → ℝ} {K : ℝ}
    (hw : Measurable W) (hk : ∀ p, ‖W p‖ ≤ K)
    (he : (∫ p, W p * F (p t) ∂μ) - (∫ p, W p * F (p s) ∂μ) =
      ∫ u in Ioc (s : ℝ) t, ∫ p, W p * B (p u.toNNReal) ∂μ) :
    (∫ p, W p * (corrected F B t p - corrected F B s p) ∂μ) = 0 := by
  have hi (v) := (state_integrable (μ := μ) hf v).bdd_mul hw.aestronglyMeasurable
    (Eventually.of_forall hk)
  have hj : Integrable (fun p => W p * (action B t p - action B s p)) μ :=
    ((action_integrable hb t).sub (action_integrable hb s)).bdd_mul hw.aestronglyMeasurable
      (Eventually.of_forall hk)
  have hu : (fun p => W p * (corrected F B t p - corrected F B s p)) =
      fun p => (W p * F (p t) - W p * F (p s)) - W p * (action B t p - action B s p) := by
    funext p
    unfold corrected
    ring
  rw [hu, integral_sub (f := fun p => W p * F (p t) - W p * F (p s)) ((hi t).sub (hi s)) hj,
    integral_sub (hi t) (hi s), he, weighted_action hb hst hw hk, sub_self]

/-- If the empirical finite-dimensional expectations converge to the path law `μ`, the
state test `F` and drift `B` are continuous, and the accelerated generators of the empirical
`F` converge uniformly to the empirical `B`, the corrected observation is a martingale
for the natural filtration under `μ`. -/
public theorem limit_martingale {Ω : ℕ → Type*} [∀ k, MeasurableSpace (Ω k)]
    {P : (k : ℕ) → ProbabilityMeasure (Ω k)} {m n : ℕ → ℕ+} {w σ ρ : ℝ}
    {μ : ProbabilityMeasure CPath}
    (e : (k : ℕ) → Evolution (m k) (n k) w σ ρ (P k : Measure (Ω k)))
    (h : FiniteLimit P (fun k t ω => empirical (m k) (n k) ((e k).X t ω)) μ)
    (hf : Continuous F) (hb : Continuous B)
    (hg : ∀ ε > 0, ∀ᶠ k in atTop, ∀ x : Configuration (m k) (n k),
      |accelerated w σ ρ (fun y => F (empirical (m k) (n k) y)) x -
        B (empirical (m k) (n k) x)| ≤ ε) :
    Martingale (corrected F B) history (μ : Measure CPath) := by
  have hi := corrected_integrable (μ := (μ : Measure CPath)) hf hb
  refine martingale_of_increments (fun t => (hf.comp_stronglyMeasurable (history_adapted t)).sub
    (action_adapted hb history_adapted t)) hi ?_
  intro s t hst A ha
  refine setIntegral_history_zero (s := s) (Z := fun p => corrected F B t p - corrected F B s p)
    ((hi t).sub (hi s)) ?_ A ha
  intro ι _ τ hτ W
  exact corrected_pairing hf hb hst (K := ‖W‖) (W := fun p => W (fun i => p (τ i)))
    (W.continuous.measurable.comp (Measurable.of_eval fun i => ContinuousMap.measurable_eval _))
    (fun _ => W.norm_coe_le_norm _) (limit_generator e h hf hb hg τ W hτ hst)

end Domains.Biology.PopulationGenetics.TwoScaleSelection
