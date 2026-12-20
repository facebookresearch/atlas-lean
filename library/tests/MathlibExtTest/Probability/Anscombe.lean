/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Probability.Anscombe
import Mathlib.Probability.Distributions.Bernoulli
import Mathlib.Probability.Independence.InfinitePi
import Mathlib.Tactic

/-! # Random horizons chosen by a coin toss -/

open MeasureTheory ProbabilityTheory Filter Set Topology Real Finset
open scoped ENNReal ProbabilityTheory

namespace MathlibExtTest.Probability.Anscombe

private noncomputable abbrev half : unitInterval := ⟨1 / 2, by constructor <;> norm_num⟩
private noncomputable abbrev coin := bernoulliMeasure true false half
private def N (n : ℕ) (b : Bool) := if b then 2 * n else 2 * n + 1
private abbrev scale (n : ℕ) : ℝ := 2 * n
private lemma scale_top : Tendsto scale atTop atTop :=
  Tendsto.pos_mul_atTop (by norm_num) tendsto_const_nhds tendsto_natCast_atTop_atTop

private lemma clock {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (c : ℕ → Ω → Bool) (hc : ∀ n, Measurable (c n)) :
    TendstoInMeasure P (fun n ω ↦ (N n (c n ω) : ℝ) / scale n) atTop (fun _ ↦ 1) := by
  apply tendstoInMeasure_of_tendsto_ae
  · intro n
    exact ((measurable_of_countable (fun b ↦ (N n b : ℝ) / scale n)).comp
      (hc n)).aestronglyMeasurable
  · apply ae_of_all; intro ω
    have hzero : Tendsto (fun n ↦ 1 / scale n) atTop (𝓝 0) := tendsto_const_nhds.div_atTop scale_top
    have hh := (tendsto_const_nhds (x := (1 : ℝ))).add hzero; rw [add_zero] at hh
    apply (tendsto_const_nhds (x := (1 : ℝ))).squeeze' hh
    all_goals
      filter_upwards [eventually_gt_atTop (0 : ℕ)] with n hn
      have hn' : 0 < 2 * (n : ℝ) := by positivity
      cases c n ω <;> simp [N, scale, add_div, hn'.ne']

private def sign (b : Bool) : ℝ := if b then 2 else - 2
private noncomputable abbrev P := Measure.infinitePi (fun _ : ℕ ↦ coin)
private abbrev X (n : ℕ) (ω : ℕ → Bool) := sign (ω n)
private def decision (n : ℕ) (ω : ℕ → Bool) : Bool := ω 0 && ω (2 * n + 1)
private abbrev K (n : ℕ) (ω : ℕ → Bool) := N n (decision n ω)
private lemma decision_meas (n : ℕ) : Measurable (decision n) := by
  have hp : Measurable (fun ω : ℕ → Bool ↦ (ω 0, ω (2 * n + 1))) :=
    (measurable_pi_apply 0).prodMk (measurable_pi_apply _)
  exact (measurable_of_countable (fun p : Bool × Bool ↦ p.1 && p.2)).comp hp

-- Paths identical through coordinate 2n can disagree on whether the clock stops at 2n.
example (n : ℕ) : ∃ ω ω' : ℕ → Bool, (∀ i ≤ 2 * n, ω i = ω' i) ∧
    K n ω ≤ 2 * n ∧ ¬ K n ω' ≤ 2 * n := by
  refine ⟨fun _ ↦ true, fun i ↦ decide (i ≠ 2 * n + 1), ?_, ?_, ?_⟩
  · intro i hi; simp [show i ≠ 2 * n + 1 by omega]
  · simp [K, N, decision]
  · simp [K, N, decision]

-- The clock uses both a summand and a coin not observable at the earlier stopping horizon.
example : let T (n : ℕ) (ω : ℕ → Bool) := ∑ j ∈ range (K n ω), X j ω
    TendstoInDistribution (fun (n : ℕ) (ω : ℕ → Bool) ↦ T n ω / (2 * √(2 * (n : ℝ))))
      atTop id (fun _ ↦ P) (gaussianReal 0 1) ∧
    TendstoInDistribution (fun (n : ℕ) (ω : ℕ → Bool) ↦ T n ω / (2 * √(K n ω)))
      atTop id (fun _ ↦ P) (gaussianReal 0 1) := by
  intro T
  have hc (n : ℕ) : HasLaw (Function.eval n) coin P :=
    (measurePreserving_eval_infinitePi (fun _ : ℕ ↦ coin) n).hasLaw
  have hm (n : ℕ) : Measurable (X n) := (measurable_of_countable sign).comp (measurable_pi_apply n)
  have h₂ : MemLp (X 0) 2 P := MemLp.of_bound (hm 0).aestronglyMeasurable 2 (ae_of_all _ fun ω ↦ by
    change ‖sign (ω 0)‖ ≤ 2; cases ω 0 <;> norm_num [sign])
  have h₀ : P[X 0] = 0 := by
    have he := (hc 0).integral_comp (measurable_of_countable sign).aestronglyMeasurable
    change P[X 0] = _ at he; rw [he, integral_bernoulliMeasure]; norm_num [sign, half]
  have hv : Var[X 0; P] = 4 := by
    rw [variance_eq_sub h₂, h₀]; have he : X 0 ^ 2 = fun _ ↦ (4 : ℝ) := by
      funext ω; change (sign (ω 0)) ^ 2 = 4; cases ω 0 <;> norm_num [sign]
    rw [he]; simp
  have hind : iIndepFun X P :=
    iIndepFun_infinitePi (X := fun _ ↦ sign) (fun _ ↦ measurable_of_countable _)
  have hh := renyi_random_sum_clt (P := P) (l := (atTop : Filter ℕ)) (N := K) (b := scale) X hm hind
    (fun j ↦ ((hc j).identDistrib (hc 0)).comp (measurable_of_countable sign)) h₂ h₀
    (hv ▸ (by norm_num : (0 : ℝ) < 4))
    (fun i ↦ (measurable_of_countable (N i)).comp (decision_meas i)) scale_top
    (clock P decision decision_meas)
  dsimp only at hh; rw [hv, show √(4 : ℝ) = 2 by norm_num] at hh; exact hh

private def flip (n : ℕ) (b : Bool) : ℝ := if n % 2 = 0 then sign b else - sign b

-- Identical one-time marginals and an asymptotically deterministic clock do not suffice.
-- Alternating a sign and its negative lets the clock select +2 on every outcome.
example : ¬ ∀ e > 0, ∀ η > 0, ∃ d > 0, ∀ᶠ n : ℕ in atTop,
    coin.real {b | ∃ k : ℕ, |(k : ℝ) - n| < d * n ∧ e < |flip k b - flip n b|} < η := by
  intro ho
  let ν := bernoulliMeasure (2 : ℝ) (-2) half
  have law (n : ℕ) : HasLaw (flip n) ν coin := by
    refine ⟨(measurable_of_countable _).aemeasurable, ?_⟩
    rw [map_bernoulliMeasure]; by_cases hn : n%2 = 0
    · simp [flip, hn, sign, ν]
    · simp only [flip, hn, ite_false, sign, ite_true, Bool.false_eq_true, neg_neg]; dsimp [ν]
      rw [bernoulliMeasure_def, bernoulliMeasure_def]
      have he : unitInterval.toNNReal (unitInterval.symm half) = unitInterval.toNNReal half := by
        ext; norm_num [half, unitInterval.coe_toNNReal, unitInterval.coe_symm_eq]
      rw [he, add_comm]
  have hw : TendstoInDistribution flip atTop id (fun _ ↦ coin) ν :=
    tendstoInDistribution_of_identDistrib 0 (fun n ↦ (law 0).identDistrib (law n))
      ((law 0).identDistrib (MeasurePreserving.id ν).hasLaw)
  have hr := anscombe_random_index (fun n ↦ measurable_of_countable _) hw ho
    (fun n ↦ measurable_of_countable (N n)) scale_top (clock coin (fun _ ↦ id) (fun _ ↦ measurable_id))
  have he (n : ℕ) (b : Bool) : flip (N n b) b = 2 := by cases b <;> simp [flip, N, sign]
  have hh := hr.congr (fun n ↦ ae_of_all _ (he n)) (Filter.EventuallyEq.rfl)
  have hc : TendstoInDistribution (fun (_ : ℕ) (_ : Bool) ↦ (2 : ℝ)) atTop (fun _ : Bool ↦ 2)
      (fun _ ↦ coin) coin := tendstoInDistribution_const measurable_const.aemeasurable
  have hm := tendstoInDistribution_unique _ hh hc
  rw [Measure.map_id, Measure.map_const, measure_univ, one_smul] at hm
  have ha := congrArg (fun μ : Measure ℝ ↦ μ {-2}) hm
  change ν {-2} = _ at ha
  rw [bernoulliMeasure_apply_of_notMem_of_mem half (measurableSet_singleton _)
    (by norm_num) (by simp),
    Measure.dirac_apply' _ (measurableSet_singleton _)] at ha
  norm_num [Set.indicator_apply] at ha
  have hz := congrArg NNReal.toReal ha
  norm_num [half, unitInterval.coe_toNNReal, unitInterval.coe_symm_eq] at hz

end MathlibExtTest.Probability.Anscombe
