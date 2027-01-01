/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.Epidemiology.SISLogisticRateMatrix
public import Mathlib.Probability.Distributions.Gaussian.Real
public import Mathlib.Probability.Distributions.Poisson.Basic
public import MathlibExt.Probability.Process.ContinuousTimeMarkovChain.BirthDeathStationary

import Mathlib.MeasureTheory.Measure.Portmanteau
import Mathlib.Probability.CentralLimitTheorem
import Mathlib.Probability.Independence.InfinitePi
import MathlibExt.Probability.Distributions.PoissonKernel
import MathlibExt.Probability.Statistics.PoissonLikelihood
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-! # Stationary infection counts in the logistic SIS chain with restart at zero

For fixed positive death and restart rates and transmission-to-death ratio above one, a Poisson
formula approximates the positive-state masses uniformly, and the scaled counts converge in
distribution to the standard normal.

## References

* [A. H. Nzokem, *SIS Epidemic Model: Birth-and-Death Markov Chain Approach*
  (§3, Corollary 3.3, Lemmas 3.6–3.7 and Theorems 3.9–3.10) (not read; unverified)][nzokem2021sis]
-/

@[expose] public section

open Filter Topology ProbabilityTheory

namespace WantedExt.Biology.Epidemiology.SISLogisticRestart

/-- Normalised birth–death weight of `k` infected individuals in a population of size `M`.
For positive rates, this is the stationary mass of the logistic SIS chain with downward rate
`α i` and upward rate `β i (M - i) / M` at positive counts `i`. Only the row at zero changes:
when the population is nonempty, a single infection enters at rate `ε`. The normalising sum
includes the weight `1` at zero.

Source: [A. H. Nzokem, *SIS Epidemic Model: Birth-and-Death Markov Chain Approach*
(§3, construction of `θ_i` and `π_M`) (not read; unverified)][nzokem2021sis]. -/
noncomputable def stationaryMass (α β ε : ℝ) (M : ℕ) (k : Fin (M + 1)) : ℝ :=
  let Q : Matrix (Fin (M + 1)) (Fin (M + 1)) ℝ := Matrix.of fun i j =>
    if i = 0 ∧ 0 < M then
      if j = 0 then -ε else if j.val = 1 then ε else 0
    else SISLogisticExtinctionTimeWanted.sisRateMatrix M β α i j
  let w := finiteBirthDeathWeight Q
  w k / ∑ j, w j

open MeasureTheory Finset
open scoped NNReal

private noncomputable abbrev mass (r : ℝ≥0) (n x : ℕ) : ℝ :=
  (poissonMeasure (n * r)).real {x}

open MathlibExt.Probability.Statistics.PoissonLikelihood in
private lemma poisson_step (r : ℝ≥0) (x : ℕ) :
    ((x : ℝ) + 1) * (poissonMeasure r).real {x + 1} = r * (poissonMeasure r).real {x} := by
  have h := (eq_div_iff (by positivity : (x : ℝ) + 1 ≠ 0)).mp (poissonLik_succ r x)
  simpa only [poissonMeasure_real_singleton, poissonLik, mul_comm] using h

private lemma poisson_shift (r : ℝ≥0) {f : ℝ → ℝ} {s : ℝ}
    (h : HasSum (fun x : ℕ => f x * (poissonMeasure r).real {x}) s) :
    HasSum (fun x : ℕ => (x : ℝ) * f (x - 1) * (poissonMeasure r).real {x}) (r * s) := by
  rw [← hasSum_nat_add_iff' 1]
  simp only [range_one, sum_singleton, Nat.cast_zero, zero_mul, sub_zero, Nat.cast_add_one,
    add_sub_cancel_right]
  convert h.mul_left (r : ℝ) using 1
  funext x
  linear_combination f x * poisson_step r x

-- Repeated shifts give the first four falling-factorial moments of a Poisson count.
private lemma poisson_fourth (r : ℝ≥0) :
    HasSum (fun x : ℕ => ((x : ℝ) - r) ^ 4 * (poissonMeasure r).real {x})
      (r + 3 * (r : ℝ) ^ 2) := by
  have h₀ : HasSum (fun x : ℕ => (1 : ℝ) * (poissonMeasure r).real {x}) 1 := by
    simpa only [one_mul, poissonMeasure_real_singleton] using hasSum_one_poissonMeasure r
  have h₁ := poisson_shift r (f := fun _ => 1) h₀
  let step (f : ℝ → ℝ) (x : ℝ) := x * f (x - 1)
  have h₂ := poisson_shift r (f := step 1) h₁
  have h₃ := poisson_shift r (f := step (step 1)) h₂
  have h₄ := poisson_shift r (f := step (step (step 1))) h₃
  convert h₄.add ((h₃.mul_left (6 - 4 * (r : ℝ))).add
    ((h₂.mul_left (7 - 12 * (r : ℝ) + 6 * (r : ℝ) ^ 2)).add
      ((h₁.mul_left (1 - 4 * (r : ℝ) + 6 * (r : ℝ) ^ 2 - 4 * (r : ℝ) ^ 3)).add
        (h₀.mul_left ((r : ℝ) ^ 4))))) using 1
  · funext x
    simp only [step, Pi.one_apply]
    ring
  · ring

private noncomputable abbrev loss (r : ℝ≥0) (n : ℕ) (x : ℕ) := ((x : ℝ) / n - r) ^ 4

private noncomputable abbrev moment (r : ℝ≥0) (n : ℕ) : ℝ :=
  r * ((n : ℝ)⁻¹) ^ 3 + 3 * (r : ℝ) ^ 2 * ((n : ℝ)⁻¹) ^ 2

private lemma scaled_fourth (r : ℝ≥0) {n : ℕ} (hn : 0 < n) :
    HasSum (fun x => loss r n x * mass r n x) (moment r n) := by
  have h := (poisson_fourth (n * r)).mul_left (((n : ℝ)⁻¹) ^ 4)
  have hn' : (n : ℝ) ≠ 0 := by positivity
  convert h using 1
  · funext x
    simp only [loss, mass, NNReal.coe_mul, NNReal.coe_natCast]
    field_simp
  · simp only [moment, NNReal.coe_mul, NNReal.coe_natCast]
    field_simp

private lemma loss_integral (r : ℝ≥0) {n : ℕ} (hn : 0 < n) :
    Integrable (loss r n) (poissonMeasure (n * r)) ∧
      ∫ x, loss r n x ∂(poissonMeasure (n * r)) = moment r n := by
  have h := scaled_fourth r hn
  have hx (x : ℕ) : 0 ≤ loss r n x := by positivity
  constructor
  · rw [integrable_poissonMeasure_iff]
    simpa only [mass, poissonMeasure_real_singleton, Real.norm_eq_abs, abs_of_nonneg (hx _),
      mul_comm] using h.summable
  · rw [integral_poissonMeasure]
    simpa only [mass, poissonMeasure_real_singleton, smul_eq_mul, mul_comm] using h.tsum_eq

private lemma moment_vanishes (r : ℝ≥0) (c : ℝ) :
    Tendsto (fun n : ℕ => (n + c) * moment r n) atTop (𝓝 0) := by
  have hu : Tendsto (fun n : ℕ => (n : ℝ)⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop
  have h := ((tendsto_const_nhds (x := (1 : ℝ))).add (hu.const_mul c)).mul
    (((hu.pow 2).const_mul (r : ℝ)).add (hu.const_mul (3 * (r : ℝ) ^ 2)))
  simp only [mul_zero, zero_pow (by decide : 2 ≠ 0), add_zero, mul_zero] at h
  apply h.congr'
  filter_upwards [eventually_gt_atTop 0] with n hn
  have hn' : (n : ℝ) ≠ 0 := by positivity
  dsimp [moment]
  field_simp

private noncomputable def factor (n x : ℕ) : ℝ := if x < n then n / ((n : ℝ) - x) else 0

private lemma factor_bounds (n x : ℕ) : 0 ≤ factor n x ∧ factor n x ≤ n := by
  unfold factor
  split_ifs with h
  · have h' : (x : ℝ) + 1 ≤ n := by exact_mod_cast h
    exact ⟨div_nonneg (by positivity) (by linarith), div_le_self (by positivity) (by linarith)⟩
  · exact ⟨le_rfl, by positivity⟩

private lemma near_factor {r η : ℝ} (hr : r < 1) (hη : 0 < η) :
    ∃ d > 0, ∀ (n x : ℕ), 0 < n → |(x : ℝ) / n - r| < d →
      |factor n x - 1 / (1 - r)| < η := by
  have hc : ContinuousAt (fun y : ℝ => 1 / (1 - y)) r :=
    continuousAt_const.div (continuousAt_const.sub continuousAt_id) (sub_ne_zero.mpr hr.ne')
  obtain ⟨d, hd, h⟩ := Metric.continuousAt_iff.mp hc η hη
  refine ⟨min d (1 - r), lt_min hd (by linarith), fun n x hn hx => ?_⟩
  have hn' : 0 < (n : ℝ) := by exact_mod_cast hn
  have hb : (x : ℝ) / n < 1 := by linarith [(abs_lt.mp (lt_of_lt_of_le hx (min_le_right ..))).2]
  have hxn : (x : ℝ) < n := by simpa using (div_lt_iff₀ hn').1 hb
  have hval : factor n x = 1 / (1 - (x : ℝ) / n) := by
    rw [factor, ite_eq_left (by exact_mod_cast hxn)]
    field_simp
  rw [hval]
  exact h (by simpa only [Real.dist_eq] using lt_of_lt_of_le hx (min_le_left ..))

private noncomputable abbrev law (r : ℝ≥0) (n : ℕ) := poissonMeasure (n * r)

private noncomputable abbrev center (r : ℝ≥0) := 1 / (1 - (r : ℝ))

private lemma factor_integrable (r : ℝ≥0) (n : ℕ) : Integrable (factor n) (law r n) :=
  .of_bound Measurable.of_discrete.aestronglyMeasurable n (.of_forall fun x => by
    simpa only [Real.norm_eq_abs, abs_of_nonneg (factor_bounds n x).1] using (factor_bounds n x).2)

private noncomputable abbrev deviation (r : ℝ≥0) (n : ℕ) :=
  ∫ x, |factor n x - center r| ∂(law r n)

-- Off a fixed neighborhood of `r`, the fourth moment absorbs the factor's linear growth in `n`.
private lemma deviation_tendsto {r : ℝ≥0} (hr : (r : ℝ) < 1) :
    Tendsto (deviation r) atTop (𝓝 0) := by
  have hL : 0 < center r := one_div_pos.mpr (sub_pos.mpr hr)
  refine Metric.tendsto_nhds.mpr fun η hη => ?_
  obtain ⟨d, hd, hnear⟩ := near_factor hr (half_pos hη)
  have hlim := (moment_vanishes r (center r)).div_const (d ^ 4)
  rw [zero_div] at hlim
  filter_upwards [eventually_gt_atTop 0, hlim.eventually_lt_const (half_pos hη)] with n hn hm
  have hp := loss_integral r hn
  let c := (n + center r) / d ^ 4
  have hc : 0 ≤ c := by dsimp [c]; positivity
  have hbound (x : ℕ) : |factor n x - center r| ≤ η / 2 + c * loss r n x := by
    by_cases h : |(x : ℝ) / n - r| < d
    · exact (hnear n x hn h).le.trans (le_add_of_nonneg_right (mul_nonneg hc (by positivity)))
    · have hy := pow_le_pow_left₀ hd.le (le_of_not_gt h) 4
      rw [Even.pow_abs (by decide : Even 4)] at hy
      have hlarge := mul_le_mul_of_nonneg_left hy hc
      have he : c * d ^ 4 = n + center r := by dsimp [c]; field_simp
      rw [he] at hlarge
      exact (abs_sub _ _).trans <| by
        rw [abs_of_nonneg (factor_bounds n x).1, abs_of_nonneg hL.le]
        linarith only [(factor_bounds n x).2, hlarge, half_pos hη]
  have hi := integral_mono (((factor_integrable r n).sub (integrable_const _)).abs)
    ((integrable_const (η / 2)).add (hp.1.const_mul c)) hbound
  change deviation r n ≤ ∫ x, η / 2 + c * loss r n x ∂(law r n) at hi
  rw [integral_add (integrable_const _) (hp.1.const_mul c), integral_const_mul, hp.2] at hi
  simp only [integral_const, probReal_univ, one_smul] at hi
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (integral_nonneg fun _ => abs_nonneg _)]
  change deviation r n ≤ η / 2 + (n + center r) / d ^ 4 * moment r n at hi
  rw [div_mul_eq_mul_div] at hi
  linarith only [hi, hm]

private noncomputable def weighted (r : ℝ≥0) (n : ℕ) (s : Set ℕ) : ℝ :=
  ∑ x ∈ range n, s.indicator (fun x => factor n x * mass r n x) x

private lemma weighted_eq_integral (r : ℝ≥0) (n : ℕ) (s : Set ℕ) :
    weighted r n s = ∫ x, s.indicator (factor n) x ∂(law r n) := by
  rw [integral_poissonMeasure, tsum_eq_sum (s := range n)]
  · apply sum_congr rfl
    intro x _
    by_cases hx : x ∈ s <;> simp [hx, mass, poissonMeasure_real_singleton, mul_comm]
  · intro x hx
    simp only [mem_range, not_lt] at hx
    by_cases hs : x ∈ s <;> simp [hs, factor, hx.not_gt]

private lemma weighted_close (r : ℝ≥0) (n : ℕ) (s : Set ℕ) :
    |weighted r n s - center r * (law r n).real s| ≤ deviation r n := by
  have hs : MeasurableSet s := .of_discrete
  have hf := factor_integrable r n
  rw [weighted_eq_integral, mul_comm, ← smul_eq_mul, ← integral_indicator_const _ hs,
    ← integral_sub (hf.indicator hs) ((integrable_const _).indicator hs)]
  refine abs_integral_le_integral_abs.trans (integral_mono
    (((hf.indicator hs).sub ((integrable_const _).indicator hs)).abs)
    ((hf.sub (integrable_const _)).abs) fun x => ?_)
  by_cases hx : x ∈ s <;> simp [hx]

private lemma weighted_error {r : ℝ≥0} (hr : (r : ℝ) < 1) (s : ℕ → Set ℕ) :
    Tendsto (fun n => weighted r n (s n) - center r * (law r n).real (s n)) atTop (𝓝 0) :=
  squeeze_zero_norm (fun n => weighted_close r n (s n)) (deviation_tendsto hr)

private lemma weighted_full {r : ℝ≥0} (hr : (r : ℝ) < 1) :
    Tendsto (fun n => weighted r n Set.univ) atTop (𝓝 (center r)) := by
  simpa using (weighted_error hr (fun _ => Set.univ)).add_const (center r)

private lemma truncated_mass {r : ℝ≥0} (hr : (r : ℝ) < 1) :
    Tendsto (fun n => ∑ x ∈ range n, mass r n x) atTop (𝓝 1) := by
  have he := weighted_error hr (fun n => (range n : Set ℕ))
  have hw (n : ℕ) : weighted r n (range n) = weighted r n Set.univ := by
    unfold weighted
    exact sum_congr rfl fun x hx => by simp [mem_range.mp hx]
  simp only [hw] at he
  have h := ((weighted_full hr).sub he).div_const (center r)
  have hc : center r ≠ 0 := (one_div_pos.mpr (sub_pos.mpr hr)).ne'
  simp only [sub_sub_cancel, sub_zero, mul_div_cancel_left₀ _ hc, div_self hc] at h
  convert h using 1
  funext n
  exact sum_measureReal_preimage_singleton (μ := law r n) (f := id) (range n)
    (fun _ _ => .of_discrete)

private noncomputable abbrev edge (r : ℝ≥0) (n : ℕ) := n * mass r n (n - 1)

private lemma edge_vanishes {r : ℝ≥0} (hr : (r : ℝ) < 1) :
    Tendsto (edge r) atTop (𝓝 0) := by
  refine squeeze_zero' (.of_forall fun n => mul_nonneg (by positivity) measureReal_nonneg) ?_
    (by simpa using (deviation_tendsto hr).const_mul 2)
  filter_upwards [eventually_gt_atTop 0,
    tendsto_natCast_atTop_atTop.eventually_ge_atTop (2 * center r)] with n hn hnL
  have hmem : n - 1 ∈ range n := mem_range.mpr (by omega)
  have hfac : factor n (n - 1) = n := by
    simp [factor, mem_range.mp hmem, Nat.cast_sub (show 1 ≤ n by omega)]
  have hw : weighted r n {n - 1} = edge r n := by
    simp [weighted, Set.indicator, Finset.sum_ite_eq', hmem, hfac]
  have h := weighted_close r n {n - 1}
  rw [hw] at h
  have h₁ := (le_abs_self _).trans h
  have h₂ := mul_le_mul_of_nonneg_right hnL (measureReal_nonneg (μ := law r n) (s := {n - 1}))
  change (n : ℝ) * mass r n (n - 1) - center r * mass r n (n - 1) ≤ _ at h₁
  change (2 * center r) * mass r n (n - 1) ≤ n * mass r n (n - 1) at h₂
  change n * mass r n (n - 1) ≤ 2 * deviation r n
  linarith only [h₁, h₂]

private noncomputable abbrev score (r : ℝ≥0) (x : ℕ) := ((r : ℝ) - x) / Real.sqrt r

private lemma score_moments {r : ℝ≥0} (hr : 0 < r) :
    (∫ x, score r x ∂(poissonMeasure r)) = 0 ∧
      (∫ x, (score r x) ^ 2 ∂(poissonMeasure r)) = 1 := by
  have hv := variance_eq_integral (μ := poissonMeasure r) (X := fun x : ℕ => (x : ℝ))
    Measurable.of_discrete.aemeasurable
  rw [variance_natCast_poissonMeasure, integral_natCast_poissonMeasure] at hv
  constructor
  · simp only [score, integral_div, integral_sub (integrable_const _)
      (integrable_natCast_poissonMeasure r), integral_const, probReal_univ, one_smul,
      integral_natCast_poissonMeasure, sub_self, zero_div]
  · have he (x : ℕ) : ((r : ℝ) - x) ^ 2 = ((x : ℝ) - r) ^ 2 := by ring
    simp only [score, div_pow, integral_div, he, ← hv]
    rw [Real.sq_sqrt (NNReal.coe_nonneg r), div_self (NNReal.coe_ne_zero.mpr hr.ne')]

private noncomputable abbrev event (r : ℝ≥0) (n : ℕ) (z : ℝ) : Set ℕ :=
  {x | ((n : ℝ) * r - x) / Real.sqrt (n * r) ≤ z}

private lemma poisson_cdf {r : ℝ≥0} (hr : 0 < r) (z : ℝ) :
    Tendsto (fun n => (law r n).real (event r n z)) atTop
      (𝓝 ((gaussianReal 0 1).real (Set.Iic z))) := by
  let P := Measure.infinitePi (fun _ : ℕ => poissonMeasure r)
  let K (i : ℕ) (ω : ℕ → ℕ) := ω i
  have hind : iIndepFun K P := iIndepFun_infinitePi (X := fun _ => id) fun _ => measurable_id
  have hk (i : ℕ) : HasLaw (K i) (poissonMeasure r) P :=
    ⟨(measurable_pi_apply i).aemeasurable, Measure.infinitePi_map_eval _ i⟩
  let Y (i : ℕ) := score r ∘ K i
  have hm := score_moments hr
  have hm₀ : ∫ ω, Y 0 ω ∂P = 0 := ((hk 0).integral_comp
    (f := score r) Measurable.of_discrete.aestronglyMeasurable).trans hm.1
  have hm₁ : ∫ ω, (Y 0 ^ 2) ω ∂P = 1 := ((hk 0).integral_comp
    (f := fun x => score r x ^ 2) Measurable.of_discrete.aestronglyMeasurable).trans hm.2
  have hclt := tendstoInDistribution_inv_sqrt_mul_sum (X := Y)
    (HasLaw.id (μ := gaussianReal 0 1)) hm₀ hm₁
    (hind.comp (fun _ => score r) (fun _ => Measurable.of_discrete))
    (fun i => ((hk i).identDistrib (hk 0)).comp Measurable.of_discrete)
  have h := ProbabilityMeasure.tendsto_measure_of_null_frontier_of_tendsto' hclt.tendsto
    (E := Set.Iic z) (by
      change (Measure.map id (gaussianReal 0 1)) (frontier (Set.Iic z)) = 0
      rw [Measure.map_id, frontier_Iic]
      exact gaussianReal_absolutelyContinuous 0 one_ne_zero (measure_singleton z))
  change Tendsto _ atTop (𝓝 ((Measure.map id (gaussianReal 0 1)) (Set.Iic z))) at h
  rw [Measure.map_id] at h
  have hreal := (ENNReal.tendsto_toReal (measure_ne_top (gaussianReal 0 1) _)).comp h
  apply hreal.congr
  intro n
  change ((P.map _).real (Set.Iic z)) = _
  rw [measureReal_def, Measure.map_apply _ measurableSet_Iic]
  · have hsum := hind.hasLaw_sum_poissonMeasure hk (range n)
    simp only [sum_const, card_range, nsmul_eq_mul] at hsum
    have heq (ω : ℕ → ℕ) : (Real.sqrt n)⁻¹ * ∑ i ∈ range n, Y i ω =
        ((n : ℝ) * r - ((∑ i ∈ range n, K i ω : ℕ) : ℝ)) / Real.sqrt (n * r) := by
      simp only [Y, Function.comp_apply, score]
      rw [← sum_div, sum_sub_distrib]
      simp only [sum_const, card_range, nsmul_eq_mul, Nat.cast_sum,
        Real.sqrt_mul (Nat.cast_nonneg n), div_eq_mul_inv, mul_inv_rev]
      ring
    convert hsum.measureReal_eq (p := fun x => x ∈ event r n z) (.of_discrete) using 1
    congr 2
    ext ω
    simp [heq, event]
  · dsimp [Y, K, score]
    fun_prop

-- Rescale all weights together: at positive states only the reflected Poisson mass and `n/k`
-- remain, and the rate ratio `a = α/ε` fixes the weight at zero by balance with state one.
private noncomputable def raw (a : ℝ) (r : ℝ≥0) (n k : ℕ) : ℝ :=
  if k = 0 then a * edge r n else n / (k : ℝ) * mass r n (n - k)

private lemma sum_raw (a : ℝ) (r : ℝ≥0) (n : ℕ) (p : ℕ → Prop) [DecidablePred p] :
    ∑ k : Fin (n + 1) with p k.val, raw a r n k =
      (if p 0 then a * edge r n else 0) + weighted r n {x | p (n - x)} := by
  rw [sum_filter, Fin.sum_univ_succ]
  simp only [Fin.val_zero, Fin.val_succ, raw, Nat.add_one_ne_zero, ite_false, ite_true,
    Nat.cast_add_one]
  congr 1
  rw [Fin.sum_univ_eq_sum_range (fun k : ℕ => if p (k + 1) then
    n / ((k : ℝ) + 1) * mass r n (n - (k + 1)) else 0)]
  unfold weighted
  rw [← sum_range_reflect (fun x => Set.indicator {x | p (n - x)}
    (fun x => factor n x * mass r n x) x) n]
  apply sum_congr rfl
  intro j hj
  have hj' := mem_range.mp hj
  have hx : n - 1 - j < n := by omega
  have he : n - (n - 1 - j) = j + 1 := by omega
  have hc : (n : ℝ) - (n - 1 - j : ℕ) = j + 1 := by
    rw [← Nat.cast_sub hx.le, he, Nat.cast_add_one]
  simp only [Set.indicator, Set.mem_ofPred_eq, he, factor, ite_eq_left hx, hc,
    show n - (j + 1) = n - 1 - j by omega]

private lemma normalized_weights {n : ℕ} (Q : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ)
    (u : Fin (n + 1) → ℝ) (hu : u 0 ≠ 0)
    (hstep : ∀ i : Fin n, u i.succ = u i.castSucc * (Q i.castSucc i.succ / Q i.succ i.castSucc))
    (k : Fin (n + 1)) :
    finiteBirthDeathWeight Q k / ∑ i, finiteBirthDeathWeight Q i = u k / ∑ i, u i := by
  have h (i : Fin (n + 1)) : finiteBirthDeathWeight Q i = u i / u 0 := by
    induction i using Fin.induction with
    | zero => simp [finiteBirthDeathWeight, hu]
    | succ j ih =>
      have hs : univ.filter (fun l : Fin n => l.val < j.succ.val) =
          insert j (univ.filter fun l : Fin n => l.val < j.val) := by
        ext l
        simp only [mem_filter, mem_univ, true_and, mem_insert, Fin.val_succ, Fin.ext_iff]
        omega
      rw [finiteBirthDeathWeight, hs, prod_insert (by simp), hstep j]
      change _ * finiteBirthDeathWeight Q j.castSucc = _
      rw [ih]
      ring
  simp_rw [h]
  rw [← sum_div, div_div_div_cancel_right₀ hu]

private lemma raw_step {α β ε : ℝ} {r : ℝ≥0} {n j : ℕ} (hn : j < n)
    (hα : 0 < α) (hε : 0 < ε) (hβα : β * (r : ℝ) = α) :
    raw (α / ε) r n (j + 1) = raw (α / ε) r n j *
      ((if j = 0 then ε else β * j * (1 - (j : ℝ) / n)) / (α * ((j : ℝ) + 1))) := by
  by_cases hj : j = 0
  · subst j
    simp [raw, edge, field]
  have hrec := poisson_step (n * r) (n - (j + 1))
  have he : n - (j + 1) + 1 = n - j := by omega
  have hc : ((n - (j + 1) : ℕ) : ℝ) + 1 = n - (j : ℝ) := by
    rw [← Nat.cast_add_one, he, Nat.cast_sub hn.le]
  simp only [he, hc, NNReal.coe_mul, NNReal.coe_natCast] at hrec
  simp only [raw, ite_eq_right (Nat.add_one_ne_zero j), ite_eq_right hj, Nat.cast_add_one]
  calc
    _ = β / (α * ((j : ℝ) + 1)) * ((n : ℝ) * r * mass r n (n - (j + 1))) := by
      field_simp
      linear_combination -((n : ℝ) * mass r n (n - (j + 1))) * hβα
    _ = _ := by
      rw [← hrec]
      have hn' : (n : ℝ) ≠ 0 := by exact_mod_cast (show n ≠ 0 by omega)
      have hj' : (j : ℝ) ≠ 0 := by exact_mod_cast hj
      field_simp

private noncomputable abbrev normalizer (a : ℝ) (r : ℝ≥0) (n : ℕ) :=
  a * edge r n + weighted r n Set.univ

private lemma stationary_eq {α β ε : ℝ} {r : ℝ≥0} {n : ℕ} (hn : 0 < n)
    (hα : 0 < α) (hε : 0 < ε) (hr : 0 < r) (hβα : β * (r : ℝ) = α) (k : Fin (n + 1)) :
    stationaryMass α β ε n k = raw (α / ε) r n k / normalizer (α / ε) r n := by
  have hsum := sum_raw (α / ε) r n (fun _ => True)
  simp only [sum_filter, ite_true, Set.ofPred_true] at hsum
  change _ = _ / (α / ε * edge r n + weighted r n Set.univ)
  rw [← hsum]
  unfold stationaryMass
  refine normalized_weights _ (fun i => raw (α / ε) r n i) ?_ ?_ k
  · have hp := poissonMeasure_real_singleton_pos (n - 1) (mul_pos (Nat.cast_pos.mpr hn) hr)
    simp only [Fin.val_zero, raw, ite_true, edge]
    exact (mul_pos (div_pos hα hε) (mul_pos (Nat.cast_pos.mpr hn) hp)).ne'
  · intro i
    convert raw_step (r := r) (ε := ε) i.isLt hα hε hβα using 3
    all_goals simp only [Matrix.of_apply, SISLogisticExtinctionTimeWanted.sisRateMatrix,
      Fin.ext_iff, Fin.val_zero, Fin.val_succ, Fin.val_castSucc, hn, and_true,
      Nat.add_one_ne_zero, Nat.add_one_inj, Nat.cast_add_one, ite_false, ite_true]
    all_goals grind

private lemma total_limit {r : ℝ≥0} (hr : (r : ℝ) < 1) (a : ℝ) :
    Tendsto (normalizer a r) atTop (𝓝 (center r)) := by
  simpa using ((edge_vanishes hr).const_mul a).add (weighted_full hr)

private lemma uniform_limit {α β ε : ℝ} {r : ℝ≥0} (hr : 0 < r) (hr' : (r : ℝ) < 1)
    (hα : 0 < α) (hε : 0 < ε) (hβα : β * (r : ℝ) = α) (δ : ℝ) (hδ : 0 < δ) :
    ∀ᶠ n : ℕ in atTop, ∀ k : Fin (n + 1), 0 < k.val →
      |stationaryMass α β ε n k /
        ((1 - r) * (n / (k.val : ℝ)) * mass r n (n - k.val)) - 1| < δ := by
  have htot := total_limit hr' (α / ε)
  have hL : 0 < center r := one_div_pos.mpr (sub_pos.mpr hr')
  have he : Tendsto (fun n => (normalizer (α / ε) r n)⁻¹ / (1 - r)) atTop (𝓝 1) := by
    convert (htot.inv₀ hL.ne').div_const (1 - (r : ℝ)) using 1
    simp [center, (sub_pos.mpr hr').ne']
  filter_upwards [Metric.tendsto_nhds.mp he δ hδ, htot.eventually_ne hL.ne',
    eventually_gt_atTop 0] with n h hnz hn
  intro k hk
  have hp := poissonMeasure_real_singleton_pos (n - k.val) (mul_pos (Nat.cast_pos.mpr hn) hr)
  have hp' : mass r n (n - k.val) ≠ 0 := hp.ne'
  have hk' : (k.val : ℝ) ≠ 0 := by exact_mod_cast hk.ne'
  rw [stationary_eq hn hα hε hr hβα, raw, ite_eq_right hk.ne']
  convert h using 2
  rw [Real.dist_eq]
  congr 2
  field_simp

private noncomputable abbrev below (r : ℝ≥0) (n : ℕ) (z : ℝ) (k : ℕ) :=
  ((k : ℝ) - (1 - r) * n) / Real.sqrt (n * r) ≤ z

private lemma raw_cdf (a : ℝ) (r : ℝ≥0) (n : ℕ) (z : ℝ) :
    ∑ k : Fin (n + 1) with below r n z k.val, raw a r n k =
      (if below r n z 0 then a * edge r n else 0) + weighted r n (event r n z) := by
  rw [sum_raw a r n (below r n z)]
  congr 1
  apply sum_congr rfl
  intro x hx
  have he : below r n z (n - x) ↔ x ∈ event r n z := by
    unfold below event
    simp only [Set.mem_ofPred_eq, Nat.cast_sub (mem_range.mp hx).le]
    ring_nf
  simp only [Set.indicator, Set.mem_ofPred_eq, he]

private lemma stationary_cdf {α β ε : ℝ} {r : ℝ≥0} (hr : 0 < r) (hr' : (r : ℝ) < 1)
    (hα : 0 < α) (hε : 0 < ε) (hβα : β * (r : ℝ) = α) (z : ℝ) :
    Tendsto (fun n => ∑ k : Fin (n + 1) with below r n z k.val, stationaryMass α β ε n k)
      atTop (𝓝 ((gaussianReal 0 1).real (Set.Iic z))) := by
  let a := α / ε
  have hb : Tendsto (fun n => if below r n z 0 then a * edge r n else 0) atTop (𝓝 0) := by
    have hzero := ((edge_vanishes hr').const_mul a).norm
    rw [mul_zero, norm_zero] at hzero
    refine squeeze_zero_norm (fun n => ?_) hzero
    split_ifs
    · exact le_rfl
    · simpa only [norm_zero] using norm_nonneg (a * edge r n)
  have hw := (weighted_error hr' (fun n => event r n z)).add
    ((poisson_cdf hr z).const_mul (center r))
  simp only [sub_add_cancel, zero_add] at hw
  have hL : center r ≠ 0 := (one_div_pos.mpr (sub_pos.mpr hr')).ne'
  have h := (hb.add hw).div (total_limit hr' a) hL
  simp only [zero_add, mul_div_cancel_left₀ _ hL] at h
  apply h.congr'
  filter_upwards [eventually_gt_atTop 0] with n hn
  simp only [Pi.div_apply, a, stationary_eq hn hα hε hr hβα, ← sum_div, raw_cdf]

/-- Fix a death rate `α > 0`, a transmission rate `β` with `R = β / α > 1`, and an external
infection rate `ε > 0` acting only at zero. For `X` of law `Poisson(M/R)`, the ratio of the
stationary mass at `k` to `((R-1)/R) (M/k) P(X = M-k)` tends to one uniformly over `1 ≤ k ≤ M`
as `M → ∞`. The conditional mean of `M/(M-X)` given `X < M` tends to `R/(R-1)`.
For the full stationary law, including zero, centring at `(1-1/R) M` and scaling by `√(M/R)`
gives convergence of the distribution function to that of the standard normal at every real `z`.

Source: [A. H. Nzokem, *SIS Epidemic Model: Birth-and-Death Markov Chain Approach*
(§3, Corollary 3.3, Lemmas 3.6–3.7 and Theorems 3.9–3.10) (not read; unverified)][nzokem2021sis]. -/
theorem stationaryMass_poisson_and_normal_limit (α β ε : ℝ)
    (hα : 0 < α) (hR : 1 < β / α) (hε : 0 < ε) :
    let R := β / α
    let p := fun M x : ℕ => (poissonMeasure (Real.toNNReal (M / R))).real {x}
    let π := stationaryMass α β ε
    (∀ δ : ℝ, 0 < δ → ∀ᶠ M : ℕ in atTop, ∀ k : Fin (M + 1), 0 < k.val →
      |π M k / ((R - 1) / R * (M / (k.val : ℝ)) * p M (M - k.val)) - 1| < δ) ∧
    Tendsto (fun M : ℕ =>
      (∑ x ∈ Finset.range M, (M : ℝ) / ((M : ℝ) - x) * p M x) /
        ∑ x ∈ Finset.range M, p M x) atTop (𝓝 (R / (R - 1))) ∧
    ∀ z : ℝ, Tendsto (fun M : ℕ =>
      ∑ k : Fin (M + 1) with ((k.val : ℝ) - (1 - 1 / R) * M) / Real.sqrt (M / R) ≤ z,
        π M k) atTop (𝓝 ((gaussianReal 0 1).real (Set.Iic z))) := by
  intro R p π
  have hR' : 1 < R := hR
  have hpos : 0 < R := zero_lt_one.trans hR'
  let r := (1 / R).toNNReal
  have hc : (r : ℝ) = 1 / R := Real.coe_toNNReal _ (by positivity)
  have h₀ : 0 < r := Real.toNNReal_pos.mpr (by positivity)
  have h₁ : (r : ℝ) < 1 := by rw [hc]; exact (div_lt_one hpos).mpr hR'
  have hβα : β * (r : ℝ) = α := by
    rw [hc, show R = β / α from rfl]
    have hβ := (lt_div_iff₀ hα).mp hR
    have hβ' : 0 < β := by linarith
    field_simp
  have hmul (n : ℕ) : (n : ℝ) / R = n * (r : ℝ) := by rw [hc]; ring
  have hp (n x : ℕ) : p n x = mass r n x := by
    have hrate : Real.toNNReal (n / R) = (n : ℝ≥0) * r := by
      apply NNReal.eq
      rw [Real.coe_toNNReal _ (by positivity), NNReal.coe_mul, NNReal.coe_natCast, hmul]
    change (poissonMeasure _).real {x} = (poissonMeasure _).real {x}
    rw [hrate]
  have hratio : (R - 1) / R = 1 - (r : ℝ) := by rw [hc]; field_simp
  have hcenter : R / (R - 1) = center r := by
    rw [center, hc]
    field_simp
  simp only [hp, hratio, hcenter]
  refine ⟨uniform_limit h₀ h₁ hα hε hβα, ?_, ?_⟩
  · have hw (n : ℕ) : weighted r n Set.univ =
        ∑ x ∈ range n, (n : ℝ) / ((n : ℝ) - x) * mass r n x := by
      unfold weighted
      exact sum_congr rfl fun x hx => by simp [factor, mem_range.mp hx]
    have h := (weighted_full h₁).div (truncated_mass h₁) one_ne_zero
    rw [div_one] at h
    apply h.congr
    intro n
    simp only [Pi.div_apply, hw]
  · intro z
    simpa only [hmul, ← hc, below] using stationary_cdf h₀ h₁ hα hε hβα z

end WantedExt.Biology.Epidemiology.SISLogisticRestart
