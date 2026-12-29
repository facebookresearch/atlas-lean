/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Probability.BranchingProcess.LogisticTwoType.Paths
public import MathlibExt.Probability.BranchingProcess.LogisticTwoType.Frequency
import Mathlib.MeasureTheory.Integral.Indicator

/-!
# A localized frequency process

In a scaling regime choose a shrinking tube and a finite step budget for each capacity. On
every fixed accelerated interval starting at zero, the probability of leaving the tube or
exhausting the budget tends to zero. Before either stop the frequencies agree for positive
clocks and capacity. The stopped process has measurable evaluations and is right locally
constant.
-/

@[expose] public section

open MeasureTheory Filter Topology ProbabilityTheory
open scoped ENNReal NNReal

namespace MathlibExt.Probability.LogisticBranching

noncomputable section

namespace Regime

variable (R : Regime) {K : ℕ}

/-- For every regime `R` and `K > 0`, the accelerated arrival times tend to infinity almost
surely under `R.inputs K` as the jump index tends to infinity. -/
lemma ae_diverges (hK : 0 < K) :
    ∀ᵐ ω ∂R.inputs K, Tendsto (fun j => arrival (R.rates K) K j ω) atTop atTop :=
  ae_arrival_atTop_rateMeasure R.hm hK (R.hp.integrable_offspring K)
    (R.hn.integrable_offspring K) _ _ _

private lemma late_arrival (hK : 0 < K) (t : ℝ) :
    Tendsto (fun J => (R.inputs K).real {ω | arrival (R.rates K) K J ω ≤ t})
      atTop (𝓝 0) := by
  have h := tendsto_measure_of_ae_tendsto_indicator_of_isFiniteMeasure atTop
    (μ := R.inputs K) (As := fun J => {ω | arrival (R.rates K) K J ω ≤ t})
    MeasurableSet.empty (fun J => measurableSet_le (measurable_arrival _ _ J) measurable_const)
    (by
      filter_upwards [R.ae_diverges hK] with ω hω
      filter_upwards [hω.eventually (eventually_gt_atTop t)] with J hJ
      exact iff_of_false (not_le.mpr hJ) id)
  rw [measure_empty] at h
  simpa only [Function.comp_def, Measure.real, ENNReal.toReal_zero] using
    (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp h

/-- Leaving a tube of radius `d` or reaching step `J` by accelerated time `t`. -/
def fails (K : ℕ) (d : ℝ) (J : ℕ) (t : ℝ) :=
  exitBy (R.rates K) K (tube K d) t ∪ {ω | arrival (R.rates K) K J ω ≤ t}

/-- There are radii tending to zero, bounded above by one half, and step budgets such
that the probability of either stop tends to zero for each time. -/
lemma exists_limits :
    ∃ r : ℕ → ℝ, ∃ j : ℕ → ℕ, (∀ K, r K ≤ 1 / 2) ∧ Tendsto r atTop (𝓝 0) ∧
      ∀ t, Tendsto (fun K => (R.inputs K).real (R.fails K (r K) (j K) t)) atTop (𝓝 0) := by
  classical
  let b (n : ℕ) := 1 / ((n : ℝ) + 2)
  have hb (n) : 0 < b n := by unfold b; positivity
  have hb' (n) : b n ≤ 1 / 2 := one_div_le_one_div_of_le (by norm_num) (by simp)
  have hb0 : Tendsto b atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (tendsto_atTop_add_const_right _ 2 tendsto_natCast_atTop_atTop)
  let p (K n : ℕ) := ∃ J, (R.inputs K).real (R.fails K (b n) J n) ≤ b n
  have hp (n) : ∀ᶠ K in atTop, p K n := by
    have hh := half_pos (hb n)
    filter_upwards [eventually_gt_atTop 0,
      (R.tendsto_exit (hb n) (hb' n) (Nat.cast_nonneg n)).eventually
        (gt_mem_nhds hh)] with K hK he
    obtain ⟨J, hJ⟩ := ((R.late_arrival hK n).eventually (gt_mem_nhds hh)).exists
    exact ⟨J, (measureReal_union_le _ _).trans ((add_le_add (le_of_lt he) (le_of_lt hJ)).trans
      (add_halves _).le)⟩
  let N (K : ℕ) := Nat.findGreatest (p K) K
  have hN : Tendsto N atTop atTop := by
    refine tendsto_atTop.mpr fun n => ?_
    filter_upwards [eventually_ge_atTop n, hp n] with K hk h using Nat.le_findGreatest hk h
  let j (K : ℕ) := if h : p K (N K) then h.choose else 0
  refine ⟨b ∘ N, j, fun K => hb' (N K), hb0.comp hN, fun t => ?_⟩
  refine squeeze_zero' (.of_forall fun _ => measureReal_nonneg) ?_ (hb0.comp hN)
  filter_upwards [hp 0, (tendsto_natCast_atTop_atTop.comp hN).eventually
    (eventually_ge_atTop t)] with K hk ht
  have h : p K (N K) := Nat.findGreatest_spec (Nat.zero_le _) hk
  dsimp only [Function.comp_apply, j]
  rw [dite_eq_left h]
  refine (measureReal_mono ?_).trans h.choose_spec
  rintro ω (⟨i, hi, hi'⟩ | ha)
  · exact Or.inl ⟨i, hi.trans ht, hi'⟩
  · exact Or.inr (le_trans ha ht)

/-- Radius chosen for localization at capacity `K`. -/
def radius : ℕ → ℝ := R.exists_limits.choose

/-- Maximum number of steps retained in the localized process. -/
def budget : ℕ → ℕ := R.exists_limits.choose_spec.choose

/-- For each regime `R` and natural `K`, the chosen localization radius `R.radius K` is at most
`1 / 2`. -/
lemma radius_le (K : ℕ) : R.radius K ≤ 1 / 2 := R.exists_limits.choose_spec.choose_spec.1 K

/-- For each regime `R`, the localization radius `R.radius K` tends to zero as `K` tends to
infinity. -/
lemma radius_limit : Tendsto R.radius atTop (𝓝 0) := R.exists_limits.choose_spec.choose_spec.2.1

/-- Event that the tube has been left or the step budget reached by time `t`. -/
def stoppedBy (K : ℕ) (t : ℝ) := R.fails K (R.radius K) (R.budget K) t

/-- For each regime `R`, natural `K`, and real `t`, the event of leaving the chosen tube or
reaching the jump budget by time `t` is measurable. -/
lemma measurableSet_stoppedBy (K : ℕ) (t : ℝ) : MeasurableSet (R.stoppedBy K t) :=
  (measurableSet_exitBy _ _ _ _).union
    (measurableSet_le (measurable_arrival _ _ _) measurable_const)

/-- For each regime `R` and fixed real `t`, the probability under `R.inputs K` of leaving the
chosen tube or reaching the jump budget by time `t` tends to zero as `K` tends to infinity. -/
lemma tendsto_stoppedBy (t : ℝ) :
    Tendsto (fun K => (R.inputs K).real (R.stoppedBy K t)) atTop (𝓝 0) :=
  R.exists_limits.choose_spec.choose_spec.2.2 t

/-- Frequency stopped upon leaving the tube or exhausting the step budget. -/
def localized (K : ℕ) (t : ℝ) (ω : Sample (ℕ × ℕ)) :=
  fraction (stoppedState (R.rates K) K (tube K (R.radius K)) (R.budget K) t ω)

/-- The discrete generator at the stopped state, zero outside the tube or at the budget. -/
def active (K : ℕ) (φ : ℝ → ℝ) :=
  activeValue (R.rates K) K (tube K (R.radius K)) (R.budget K) (R.discreteGenerator K φ)

/-- For every regime, natural `K`, real time, and sample, the localized fraction lies in
`[0, 1]`. -/
lemma localized_mem (K : ℕ) (t : ℝ) (ω : Sample (ℕ × ℕ)) :
    R.localized K t ω ∈ Set.Icc (0 : ℝ) 1 := fraction_mem _

private lemma measurable_uncurry_localized (K : ℕ) :
    Measurable (Function.uncurry (R.localized K)) :=
  (Measurable.of_discrete (f := fraction)).comp (measurable_stoppedState _ _ _ _)

/-- For every regime, natural `K`, and fixed real time, the localized fraction is measurable in
the sample. -/
lemma measurable_localized (K : ℕ) (t : ℝ) : Measurable (R.localized K t) :=
  (R.measurable_uncurry_localized K).of_uncurry_left

/-- For every regime `R`, natural `K`, and real function `φ` on `ℝ`, `R.active K φ` is jointly
measurable in real time and sample. -/
lemma measurable_active (K : ℕ) (φ : ℝ → ℝ) :
    Measurable (Function.uncurry (R.active K φ)) := measurable_activeValue _ _ _ _ _

/-- For every regime `R` and `K > 0`, the localized fraction at time zero equals the initial
fraction almost surely under `R.inputs K`. -/
lemma localized_zero (hK : 0 < K) :
    R.localized K 0 =ᵐ[R.inputs K] fun ω => fraction ω.1 := by
  filter_upwards [ae_positive_clocks (R.rates K) (R.ν K)] with ω hω
  rw [localized, stoppedState_zero _ (Nat.cast_pos.mpr hK) hω]

/-- For every regime, natural `K`, sample, and real time `t`, the localized fraction equals its
value at `t` throughout some right neighborhood of `t`. -/
lemma localized_right (K : ℕ) (ω : Sample (ℕ × ℕ)) (t : ℝ) :
    ∀ᶠ u in 𝓝[≥] t, R.localized K u ω = R.localized K t ω := by
  let A := tube K (R.radius K)
  have he (j : ℕ) : ∀ᶠ u in 𝓝[≥] t,
      stoppedIndex (R.rates K) K A u ω j = stoppedIndex (R.rates K) K A t ω j := by
    induction j with
    | zero => exact .of_forall fun _ => rfl
    | succ j ih =>
      rcases le_or_gt (arrival (R.rates K) K (j + 1) ω) t with h | h
      · filter_upwards [ih, self_mem_nhdsWithin] with u hu htu
        by_cases ha : inside A j ω
        · rw [stoppedIndex, stoppedIndex, ite_eq_left ⟨ha, h.trans htu⟩, ite_eq_left ⟨ha, h⟩]
        rw [stoppedIndex, stoppedIndex, ite_eq_right (fun hv => ha hv.1),
          ite_eq_right (fun hv => ha hv.1), hu]
      · filter_upwards [ih, (gt_mem_nhds h).filter_mono nhdsWithin_le_nhds] with u hu hut
        rw [stoppedIndex, stoppedIndex, ite_eq_right (fun hv => (not_le.mpr hut) hv.2),
          ite_eq_right (fun hv => h.not_ge hv.2), hu]
  filter_upwards [he (R.budget K)] with u hu
  exact congrArg (fun j => fraction (jumpState j ω)) hu

variable {t T : ℝ} {ω : Sample (ℕ × ℕ)}

/-- For a regime `R`, let `K > 0` and suppose all holding marks are positive and the sample is
outside `R.stoppedBy K T`. For `0 ≤ t ≤ T`, the state at time `K * t` lies in the chosen tube,
its fraction equals the localized fraction at `t`, and its discrete generator on every real
function on `ℝ` equals the active value at `t`. -/
lemma before_stop (hK : 0 < K) (hω : ∀ n, 0 < (ω.2 n).2)
    (h : ω ∉ R.stoppedBy K T) (ht : 0 ≤ t) (htT : t ≤ T) :
    R.localized K t ω = fraction (path (R.rates K) ω (K * t)) ∧
      (∀ φ, R.active K φ t ω = R.discreteGenerator K φ (path (R.rates K) ω (K * t))) ∧
      path (R.rates K) ω (K * t) ∈ tube K (R.radius K) := by
  have hK' : 0 < (K : ℝ) := Nat.cast_pos.mpr hK
  have hl : t < arrival (R.rates K) K (R.budget K) ω :=
    htT.trans_lt (lt_of_not_ge fun ha => h (.inr ha))
  obtain ⟨i, hi, h₁, h₂⟩ := exists_holding_interval ht hl
  have hm := (arrival_strictMono (R.rates K) hK' hω).monotone
  have ha : inside (tube K (R.radius K)) i ω :=
    fun j hj => Classical.byContradiction fun hn => h (.inl ⟨j, ((hm hj).trans h₁).trans htT, hn⟩)
  have hs : stoppedIndex (R.rates K) K (tube K (R.radius K)) t ω (R.budget K) = i :=
    (stoppedIndex_stable hm hi.le h₂).trans (stoppedIndex_eq_of_inside ha h₁)
  simp only [localized, active, activeValue, stoppedState, hs, hi, ha i le_rfl,
    path_eq_jumpState hK' hω h₁ h₂, and_self, ite_true, forall_const]

variable {ι : Type*} [Finite ι] {s : ℝ} {r : ι → ℝ} {G : (ι → ℝ) → ℝ} {C : ℝ}

/-- A function of localized frequencies evaluated at times `r`. -/
def past (K : ℕ) (r : ι → ℝ) (G : (ι → ℝ) → ℝ) (ω : Sample (ℕ × ℕ)) :=
  G fun i => R.localized K (r i) ω

/-- For every regime `R` and natural `K`, applying any real function `G` to the localized
fractions at finitely many fixed real times gives a measurable function of the sample. -/
lemma measurable_past (K : ℕ) (r : ι → ℝ) (G : (ι → ℝ) → ℝ) : Measurable (R.past K r G) :=
  measurable_observation (R.rates K) K (tube K (R.radius K)) (R.budget K) r
    (fun z => G fun i => fraction (z i))

/-- At positive capacity, a continuous frequency test has the stopped expectation identity
against any function of finitely many observations up to `s` that is bounded on the unit
cube, for `0 ≤ s ≤ t`. -/
theorem localized_compensation (hK : 0 < K) {φ : ℝ → ℝ} (hf : Continuous φ)
    (hG : ∀ z, (∀ i, z i ∈ Set.Icc (0 : ℝ) 1) → ‖G z‖ ≤ C)
    (hs : 0 ≤ s) (hst : s ≤ t) (hr : ∀ i, r i ≤ s) :
    (∫ ω, R.past K r G ω * (φ (R.localized K t ω) - φ (R.localized K s ω)) ∂R.inputs K) =
      ∫ u in Set.Ioc s t, ∫ ω, R.past K r G ω * R.active K φ u ω ∂R.inputs K := by
  obtain ⟨B, hb⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := 1)).exists_bound_of_continuousOn
    hf.continuousOn
  exact stopped_compensation (κ := R.rates K) (fun _ => inferInstance) (Nat.cast_pos.mpr hK)
    (finite_tube K (R.radius_le K)) (R.ν K) (R.budget K) (f := φ ∘ fraction)
    (G := fun z => G fun i => fraction (z i)) (B := B) (C := C)
    (fun a => hb _ (fraction_mem a)) (fun z => hG _ fun _ => fraction_mem _) hs hst hr

end Regime

end

end MathlibExt.Probability.LogisticBranching
