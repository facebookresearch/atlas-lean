/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Probability.BranchingProcess.SizeDependent
public import Mathlib.Probability.HasLaw
import MathlibExt.Probability.Distributions.CompetingExponentialClocks
import MathlibExt.Probability.Process.PoissonProcess

/-!
# The intrinsic death rate

Under `IsGeneralizedLogistic Λ ρ T`, the intrinsic rate `ρ 0` of replacement by zero
offspring vanishes. The proof uses measurable first-step events and an outer-measure
bound for survival throughout the interval ending at the sampling time.
-/

public section

open MeasureTheory Filter Topology
open MathlibExt.Biology.Dynamics.StochasticCRNNonExplosion
open scoped NNReal ENNReal

namespace ProbabilityTheory.SizeDependentBranching

variable {Λ : ℕ → ℕ → ℕ → ℝ≥0} {ρ : ℕ → ℝ≥0} {T : ℕ → Steps → ℝ≥0}

/-- For nonnegative rates `ρ`, if the sum of `i * ρ i` over all offspring counts is finite, then
the total event rate `eventRate ρ` is finite. -/
lemma eventRate_ne_top (h : ∑' i : ℕ, (i : ℝ≥0∞) * ρ i ≠ ⊤) : eventRate ρ ≠ ⊤ := by
  rw [eventRate, tsum_eq_add_tsum_ite 0]
  refine ENNReal.add_ne_top.mpr ⟨ENNReal.coe_ne_top, ne_top_of_le_ne_top h ?_⟩
  refine tsum_le_tsum fun i ↦ ?_
  split_ifs with hi
  · exact zero_le
  · exact le_mul_of_one_le_left' (by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hi)

/-- If the growth rate of `ρ` is positive, then its total event rate is nonzero. -/
lemma eventRate_ne_zero (h : 0 < growthRate ρ) : eventRate ρ ≠ 0 := by
  intro he
  have hz : ∀ i, ρ i = 0 := by simpa [eventRate, tsum_eq_zero_iff] using he
  simp [growthRate, hz] at h

/-- For nonnegative reals `a, b`, the image of `a` in the extended nonnegative reals is bounded
by the image of `b` plus the absolute difference of their real values. -/
lemma coe_le_add_dist (a b : ℝ≥0) :
    (a : ℝ≥0∞) ≤ b + ENNReal.ofReal |(a : ℝ) - b| := by
  have h : (a : ℝ) ≤ b + |(a : ℝ) - b| := by linarith [le_abs_self ((a : ℝ) - b)]
  simpa [ENNReal.ofReal_add b.coe_nonneg (abs_nonneg _)] using ENNReal.ofReal_le_ofReal h

namespace IsGeneralizedLogistic

variable (h : IsGeneralizedLogistic Λ ρ T) {n : ℕ}
include h

/-- Under `IsGeneralizedLogistic Λ ρ T`, for every fixed `n > 0` the sum over `i` of the
absolute differences between `Λ κ n i` and `ρ i` tends to zero as `κ` tends to infinity. -/
lemma tendsto_discrepancy (hn : 0 < n) :
    Tendsto (fun κ ↦ ∑' i, ENNReal.ofReal |(Λ κ n i : ℝ) - ρ i|) atTop (𝓝 0) := by
  obtain ⟨N, hN, hloc⟩ := h.localRates
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hloc
    (Eventually.of_forall fun _ ↦ zero_le) ?_
  filter_upwards [hN.eventually_ge_atTop n] with κ hκ
  exact le_iSup₂_of_le n (Finset.mem_Icc.mpr ⟨hn, hκ⟩) le_rfl

/-- Under `IsGeneralizedLogistic Λ ρ T`, for each fixed `n > 0` and offspring count `i`, the
rates `Λ κ n i` tend to `ρ i` in the extended nonnegative reals as `κ` tends to infinity. -/
lemma tendsto_rate (hn : 0 < n) (i : ℕ) :
    Tendsto (fun κ ↦ (Λ κ n i : ℝ≥0∞)) atTop (𝓝 (ρ i : ℝ≥0∞)) := by
  have hd : Tendsto (fun κ ↦ ENNReal.ofReal |(Λ κ n i : ℝ) - ρ i|) atTop (𝓝 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds (h.tendsto_discrepancy hn)
      (Eventually.of_forall fun _ ↦ zero_le) (Eventually.of_forall fun κ ↦
        le_tsum (fun j ↦ ENNReal.ofReal |(Λ κ n j : ℝ) - ρ j|) i)
  apply ENNReal.tendsto_coe.mpr
  apply NNReal.tendsto_coe.mp
  rw [tendsto_iff_norm_sub_tendsto_zero]
  simpa [Real.norm_eq_abs, Function.comp_def, ENNReal.toReal_ofReal (abs_nonneg _)] using
    (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp hd

/-- Under `IsGeneralizedLogistic Λ ρ T`, for each fixed `n > 0` the total event rate of `Λ κ n`
tends to that of `ρ` as `κ` tends to infinity. -/
lemma tendsto_eventRate (hn : 0 < n) :
    Tendsto (fun κ ↦ eventRate (Λ κ n)) atTop (𝓝 (eventRate ρ)) := by
  have hd := h.tendsto_discrepancy hn
  have hc : Tendsto (fun _ : ℕ ↦ eventRate ρ) atTop (𝓝 (eventRate ρ)) := tendsto_const_nhds
  have hl := ENNReal.Tendsto.sub hc hd (Or.inr ENNReal.zero_ne_top)
  have hu := hc.add hd
  rw [tsub_zero] at hl
  rw [add_zero] at hu
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hl hu ?_ ?_
  · refine Eventually.of_forall fun κ ↦ tsub_le_iff_right.mpr ?_
    rw [eventRate, eventRate, ← tsum_add]
    exact tsum_le_tsum fun i ↦ by simpa [abs_sub_comm] using coe_le_add_dist (ρ i) (Λ κ n i)
  · refine Eventually.of_forall fun κ ↦ ?_
    rw [eventRate, eventRate, ← tsum_add]
    exact tsum_le_tsum fun i ↦ coe_le_add_dist _ _

/-- Under `IsGeneralizedLogistic Λ ρ T`, each fixed nonempty population `A` is active under
`Λ κ` for all sufficiently large `κ`. -/
lemma eventually_isActive {A : Finset (List ℕ)} (hA : A.Nonempty) :
    ∀ᶠ κ in atTop, IsActive (Λ κ) A := by
  have ht := h.tendsto_eventRate hA.card_pos
  filter_upwards [ht.eventually_const_lt (pos_of_ne_zero (eventRate_ne_zero h.growthRate_pos)),
    ht.eventually (Iio_mem_nhds (lt_top_iff_ne_top.mpr (eventRate_ne_top h.tsum_mul_ne_top)))]
    with κ hlo hhi
  exact ⟨hA, ne_of_gt hlo, ne_of_lt hhi⟩

end IsGeneralizedLogistic

/-- For any rates `L` and index `k`, the clock at step `k` has the unit exponential law under
`stepLaw L`. -/
lemma clock_law (L : ℕ → ℕ → ℝ≥0) (k : ℕ) :
    HasLaw (fun ω : Steps ↦ (ω k).2) (expMeasure 1) (stepLaw L) where
  aemeasurable := (measurable_pi_apply k).snd.aemeasurable
  map_eq := by
    have : IsProbabilityMeasure (expMeasure 1) := isProbabilityMeasure_expMeasure one_pos
    apply ctmc_map_clock_infinitePi (JumpHold.stepMeasure (jumpPMF L)) _ k
    rw [JumpHold.stepMeasure, Measure.map_snd_prod, measure_univ, one_smul]

private lemma stepLaw_clock_tail (L : ℕ → ℕ → ℝ≥0) (k : ℕ) {x : ℝ} (hx : 0 ≤ x) :
    stepLaw L {ω | x < (ω k).2} = ENNReal.ofReal (Real.exp (-x)) := by
  have : IsProbabilityMeasure (expMeasure 1) := isProbabilityMeasure_expMeasure one_pos
  have ht := expMeasure_real_Ioi_of_nonneg (r := 1) one_pos hx
  rw [one_mul, Measure.real_def] at ht
  rw [← ht, ENNReal.ofReal_toReal (measure_ne_top _ _)]
  exact (clock_law L k).measure_eq (p := fun x' ↦ x < x') measurableSet_Ioi

private lemma first_death_le (L : ℕ → ℕ → ℝ≥0) (ha : IsActive L {[]}) :
    L 1 0 / eventRate (L 1) ≤ stepLaw L {ω | (ω 0).1 {[]} = ∅} := by
  have hm : Measurable (fun ω : Steps ↦ (ω 0).1 {[]}) :=
    (measurable_pi_apply _).comp (measurable_pi_apply 0).fst
  change _ ≤ stepLaw L ((fun ω : Steps ↦ (ω 0).1 {[]}) ⁻¹' {∅})
  rw [← Measure.map_apply hm (measurableSet_singleton _), stepLaw, JumpHold.map_inputMeasure_step,
    PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton _)]
  have hr : eventRate (L 1) ≠ 0 ∧ eventRate (L 1) ≠ ⊤ := by simpa using ha.2
  have he := holdRate_mul_jumpPMF ha ∅
  rw [holdRate_of_isActive ha] at he
  simp only [Finset.card_singleton, Nat.cast_one, one_mul, ENNReal.ofReal_toReal hr.2,
    Finset.sum_singleton] at he
  rw [ENNReal.div_le_iff hr.1 hr.2, mul_comm, he]
  simp [replace, children]

private lemma size_first_jump (L : ℕ → ℕ → ℝ≥0) (ω : Steps) (hp : ∀ k, 0 < (ω k).2)
    (hd : (ω 0).1 {[]} = ∅) :
    size L ω ⟨(ω 0).2 / holdRate L {[]}, (div_pos (hp 0) (holdRate_pos L _)).le⟩ = 0 := by
  have h₁ : JumpHold.jumpTime (holdRate L) {[]} ω 1 = (ω 0).2 / holdRate L {[]} := by
    simp [JumpHold.jumpTime, JumpHold.holdingTime, ctmcJumpChain]
  have h₂ : (ω 0).2 / holdRate L {[]} < JumpHold.jumpTime (holdRate L) {[]} ω (1 + 1) := by
    rw [JumpHold.jumpTime, Finset.sum_range_succ, ← JumpHold.jumpTime, h₁]
    exact lt_add_of_pos_right _ (div_pos (hp 1) (holdRate_pos _ _))
  change (JumpHold.path (holdRate L) {[]} ω ((ω 0).2 / holdRate L {[]})).card = 0
  rw [JumpHold.path_eq_ctmcJumpChain (holdRate_pos L) (fun k ↦ (hp k).le) h₁.le h₂]
  simp [ctmcJumpChain, hd]

private lemma survival_bound (L : ℕ → ℕ → ℝ≥0) (S : Steps → ℝ≥0) {G : Set Steps}
    (hg : ∀ ω ∈ G, ∀ t ≤ S ω, size L ω t ≠ 0) (ha : IsActive L {[]}) (d : ℝ≥0) :
    stepLaw L G + L 1 0 / eventRate (L 1) ≤
      1 + stepLaw L {ω | S ω ≤ d} + ENNReal.ofReal (Real.exp (-(holdRate L {[]} * d))) := by
  let D : Set Steps := {ω | (ω 0).1 {[]} = ∅}
  have hm : MeasurableSet D :=
    ((measurable_pi_apply {[]}).comp (measurable_pi_apply 0).fst) (measurableSet_singleton ∅)
  have hsub : G ≤ᵐ[stepLaw L] (Dᶜ ∪ {ω | S ω ≤ d}) ∪ {ω | holdRate L {[]} * d < (ω 0).2} := by
    filter_upwards [PoissonProcess.ae_interarrival_pos (r := 1) one_pos (clock_law L)] with ω hp
    intro hω
    by_cases hd : ω ∈ D
    · by_cases hs : S ω ≤ d
      · exact Or.inl (Or.inr hs)
      right
      change holdRate L {[]} * d < (ω 0).2
      by_contra! hn
      have hle : (ω 0).2 / holdRate L {[]} ≤ d :=
        (div_le_iff₀ (holdRate_pos _ _)).mpr (by rwa [mul_comm])
      exact hg ω hω ⟨_, (div_pos (hp 0) (holdRate_pos L {[]})).le⟩
        (le_trans (show (ω 0).2 / holdRate L {[]} ≤ (d : ℝ) from hle) (le_of_not_ge hs))
        (size_first_jump L ω hp hd)
    · exact Or.inl (Or.inl hd)
  have hs := (measure_mono_ae hsub).trans ((measure_union_le _ _).trans
    (add_le_add_left (measure_union_le _ _) _))
  rw [stepLaw_clock_tail L 0 (mul_nonneg (holdRate_pos L _).le d.coe_nonneg)] at hs
  refine (add_le_add hs (first_death_le L ha)).trans_eq ?_
  rw [add_right_comm, add_right_comm _ _ (stepLaw L D), add_comm (stepLaw L Dᶜ),
    measure_add_measure_compl hm, measure_univ]

/-- Under `IsGeneralizedLogistic Λ ρ T`, the intrinsic replacement rate for zero
offspring vanishes. -/
theorem IsGeneralizedLogistic.deathRate_eq_zero (h : IsGeneralizedLogistic Λ ρ T) : ρ 0 = 0 := by
  obtain ⟨α, _, c, _, hgood⟩ := h.superlinear
  have he := eventRate_ne_top h.tsum_mul_ne_top
  have hp := eventRate_ne_zero h.growthRate_pos
  have hr := h.tendsto_eventRate one_pos
  have hq : Tendsto (fun κ ↦ holdRate (Λ κ) {[]}) atTop (𝓝 (eventRate ρ).toReal) := by
    refine ((ENNReal.tendsto_toReal he).comp hr).congr' ?_
    filter_upwards [h.eventually_isActive (Finset.singleton_nonempty [])] with κ hκ
    simp [holdRate_of_isActive hκ]
  have hd := ENNReal.Tendsto.div (h.tendsto_rate one_pos 0) (Or.inr hp) hr (Or.inl he)
  have hb (d : ℕ) : 1 + (ρ 0 : ℝ≥0∞) / eventRate ρ ≤
      1 + ENNReal.ofReal (Real.exp (-((eventRate ρ).toReal * d))) := by
    have ht := (tendsto_const_nhds (x := (1 : ℝ≥0∞))).add (h.tendsto_atTop d)
    have hu := ht.add (ENNReal.tendsto_ofReal
      (Real.continuous_exp.continuousAt.tendsto.comp (hq.mul_const (d : ℝ)).neg))
    rw [add_zero] at hu
    refine le_of_tendsto_of_tendsto (hgood.add hd) hu ?_
    filter_upwards [h.eventually_isActive (Finset.singleton_nonempty [])] with κ hκ
    simpa only [Function.comp_apply, NNReal.coe_natCast] using survival_bound (Λ κ) (T κ)
      (G := {ω | ∀ t ≤ T κ ω, size (Λ κ) ω t ≠ 0 ∧ c / (size (Λ κ) ω t : ℝ) ^ α ≤
        growthRate (Λ κ (size (Λ κ) ω t))}) (fun _ hω t ht ↦ (hω t ht).1) hκ d
  have ht := (tendsto_natCast_atTop_atTop (R := ℝ)).const_mul_atTop (ENNReal.toReal_pos hp he)
  have hz := ge_of_tendsto (tendsto_const_nhds.add (ENNReal.tendsto_ofReal
    (Real.tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.comp ht)))) (Eventually.of_forall hb)
  have hd0 := ENNReal.le_of_add_le_add_left ENNReal.one_ne_top hz
  simpa [ENNReal.div_eq_zero_iff, he] using hd0

end ProbabilityTheory.SizeDependentBranching
