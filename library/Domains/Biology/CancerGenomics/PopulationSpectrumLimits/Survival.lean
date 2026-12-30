/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.CancerGenomics.PopulationSpectrumLimits.Tree

/-!
# Empty generations and zero limiting weight

Eventual zero weight obeys a recursion over all actual children. Assuming
almost sure convergence of the weights, a zero limit obeys the same recursion
almost surely. Both probabilities then solve the offspring generating function
equation.
-/

open Real Filter Topology MeasureTheory ProbabilityTheory
open Domains.Biology.CancerGenomics.ExponentialPopulationSFS

namespace Domains.Biology.CancerGenomics.PopulationSpectrumLimits

noncomputable section

variable {a r : ℝ} {u : PMF ℕ}

/-- The event that all sufficiently deep generations have weight zero. -/
@[expose] public def dies (a r : ℝ) : Set Noise :=
  {ω | ∀ᶠ n in atTop, weight a r n ω = 0}

/-- The eventual zero-weight event is measurable for all real parameters. -/
public theorem measurable_dies (a r : ℝ) : MeasurableSet (dies a r) := by
  have he : dies a r = ⋃ N : ℕ, ⋂ n ≥ N, {ω | weight a r n ω = 0} := by
    ext ω
    simp [dies, eventually_atTop]
  rw [he]
  exact MeasurableSet.iUnion fun _ ↦ MeasurableSet.iInter fun n ↦
    MeasurableSet.iInter fun _ ↦ measurableSet_eq_fun (measurable_weight a r n) measurable_const

/-- If all sufficiently deep generations have weight zero, the tree fails the
literal survival test at a positive time. No lifetime distribution is required. -/
public theorem not_survives_of_dies {ω : Noise} (h : ω ∈ dies a r) : ¬ Survives a ω := by
  obtain ⟨N, hN⟩ := eventually_atTop.mp h
  let S := (Finset.range N).biUnion fun n ↦ cohort n ω
  have hb (v : Individual) (hv : IsBorn ω v) : v ∈ S := by
    have hm := (mem_cohort v.length ω v).2 ⟨hv, rfl⟩
    refine Finset.mem_biUnion.mpr ⟨v.length, Finset.mem_range.mpr ?_, hm⟩
    by_contra! hn
    have hz := hN v.length hn
    rw [weight, generation_sum] at hz
    exact (exp_pos _).ne' ((Finset.sum_eq_zero_iff_of_nonneg
      (fun _ _ ↦ (exp_pos _).le)).mp hz v hm)
  let D (v : Individual) := birthTime a ω v + lifetime a ω v
  obtain ⟨b, hB⟩ := (S.finite_toSet.image D).bddAbove
  intro hs
  obtain ⟨v, hv⟩ := hs (max b 1) (lt_max_of_lt_right one_pos)
  exact hv.2.2.not_ge ((hB (Set.mem_image_of_mem D (hb v hv.1))).trans (le_max_left _ _))

private theorem dies_iff (a r : ℝ) (ω : Noise) :
    ω ∈ dies a r ↔ ∀ i ∈ Finset.range (offspring ω []), below [i] ω ∈ dies a r := by
  have he (n : ℕ) : weight a r (n + 1) ω = 0 ↔
      ∀ i ∈ Finset.range (offspring ω []), weight a r n (below [i] ω) = 0 := by
    rw [weight_succ, mul_eq_zero, or_iff_right (exp_pos _).ne',
      Finset.sum_eq_zero_iff_of_nonneg (fun _ _ ↦ weight_nonneg ..)]
  simp only [dies, Set.mem_ofPred_eq, ← eventually_all_finset, ← he]
  constructor
  · exact fun h ↦ (tendsto_add_atTop_nat 1).eventually h
  · rw [eventually_atTop, eventually_atTop]
    rintro ⟨N, h⟩
    refine ⟨N + 1, ?_⟩
    rintro (_ | n) hn
    · omega
    exact h n (by omega)

/-- If the weights converge almost surely to their series limit, the limit
is almost surely nonnegative and vanishes exactly when every actual child
subtree has zero limit. -/
public theorem zero_children (hw : ∀ᵐ ω ∂noiseLaw u,
    Tendsto (fun n ↦ weight a r n ω) atTop (𝓝 (generationLimit a r ω))) :
    ∀ᵐ ω ∂noiseLaw u, 0 ≤ generationLimit a r ω ∧
      (generationLimit a r ω = 0 ↔ ∀ i ∈ Finset.range (offspring ω []),
        generationLimit a r (below [i] ω) = 0) := by
  filter_upwards [hw, all_subtrees hw] with ω h h'
  have hlim := (tendsto_finsetSum (Finset.range (offspring ω []))
    (f := fun i n ↦ weight a r n (below [i] ω))
    (a := fun i ↦ generationLimit a r (below [i] ω)) (fun i _ ↦ h' [i])).const_mul
      (exp (-(r * lifetime a ω [])))
  have he := tendsto_nhds_unique (h.comp (tendsto_add_atTop_nat 1))
    (hlim.congr fun n ↦ (weight_succ a r n ω).symm)
  refine ⟨ge_of_tendsto h (Eventually.of_forall fun _ ↦ weight_nonneg ..), ?_⟩
  rw [he, mul_eq_zero, or_iff_right (exp_pos _).ne',
    Finset.sum_eq_zero_iff_of_nonneg (fun i _ ↦
      ge_of_tendsto (h' [i]) (Eventually.of_forall fun _ ↦ weight_nonneg ..))]

private theorem branch_probability (u : PMF ℕ) {E : Set Noise} (he : MeasurableSet E)
    (h : ∀ᵐ ω ∂noiseLaw u, ω ∈ E ↔ ∀ i ∈ Finset.range (offspring ω []), below [i] ω ∈ E) :
    (∫ k, (noiseLaw u).real E ^ k ∂u.toMeasure) = (noiseLaw u).real E := by
  let C (k : ℕ) := Set.pi (↑(Finset.range k) : Set ℕ) (fun _ ↦ E)
  have hc (k : ℕ) : MeasurableSet (C k) :=
    MeasurableSet.pi (Finset.countable_toSet _) fun _ _ ↦ he
  let F (z : ℕ × (ℕ → Noise)) := (C z.1).indicator (1 : (ℕ → Noise) → ℝ) z.2
  have hm : Measurable F := measurable_from_prod_countable_right fun k ↦
    (measurable_const (a := (1 : ℝ))).indicator (hc k)
  have hi : Integrable F (u.toMeasure.prod (forestLaw u)) := by
    apply Integrable.of_bound hm.aestronglyMeasurable 1
    filter_upwards with z
    classical
    unfold F
    rw [Set.indicator_apply]
    split <;> simp
  have hroot : MeasurePreserving (fun w : Noise ↦ (offspring w [], fun i ↦ below [i] w))
      (noiseLaw u) (u.toMeasure.prod (forestLaw u)) := by
    have hk : MeasurePreserving (fun z : IndividualNoise ↦ z.2.1) (individualLaw u)
        u.toMeasure := measurePreserving_fst.comp
      (measurePreserving_snd (μ := (volume : Measure unitInterval)) (ν := u.toMeasure.prod gapLaw))
    exact (hk.prod (MeasurePreserving.id (forestLaw u))).comp (root_forest u)
  have heq (k : ℕ) : (∫ w, F (k, w) ∂forestLaw u) = (noiseLaw u).real E ^ k := by
    change (∫ w, (C k).indicator (1 : (ℕ → Noise) → ℝ) w ∂forestLaw u) = _
    rw [integral_indicator_one (hc k), measureReal_def, forestLaw]
    unfold C
    rw [
      Measure.infinitePi_pi _ (fun _ _ ↦ he), Finset.prod_const, Finset.card_range,
      ENNReal.toReal_pow, measureReal_def]
  simp_rw [← heq]
  rw [← integral_prod _ hi, ← hroot.hasLaw.integral_comp hi.aestronglyMeasurable,
    ← integral_indicator_one he]
  apply integral_congr_ae
  filter_upwards [h] with w hw
  classical
  simp [F, C, Set.indicator, Set.mem_pi, hw]

/-- The probability of eventual zero weights solves the offspring generating
function equation for any real rates and offspring law. -/
public theorem dies_fixed (u : PMF ℕ) (a r : ℝ) :
    (∫ k, (noiseLaw u).real (dies a r) ^ k ∂u.toMeasure) = (noiseLaw u).real (dies a r) :=
  branch_probability u (measurable_dies a r) (ae_of_all _ (dies_iff a r))

/-- Given almost sure convergence of generation weights, the probability of zero
limiting weight solves the offspring generating function equation. -/
public theorem zero_fixed (hw : ∀ᵐ ω ∂noiseLaw u,
    Tendsto (fun n ↦ weight a r n ω) atTop (𝓝 (generationLimit a r ω))) :
    (∫ k, (noiseLaw u).real {ω | generationLimit a r ω = 0} ^ k ∂u.toMeasure) =
      (noiseLaw u).real {ω | generationLimit a r ω = 0} :=
  branch_probability u (measurableSet_eq_fun (measurable_generationLimit a r) measurable_const)
    ((zero_children hw).mono fun _ h ↦ h.2)

end

end Domains.Biology.CancerGenomics.PopulationSpectrumLimits
