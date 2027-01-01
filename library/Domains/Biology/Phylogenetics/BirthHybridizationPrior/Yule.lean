/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.Phylogenetics.BirthHybridizationPrior.CountProcess
import MathlibExt.Probability.Distributions.ExponentialMoments
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# The birth–hybridization process without hybridization

With hybridization rate zero every event of the birth–hybridization history is a split, and the
lineage count is the Yule process.

## Main results

* `ae_historyLaw_split`: almost surely every event is a split.
* `historyLaw_jumpTime`: from `k` lineages, the number of events by a time has a negative binomial
  law.
* `historyLaw_real_lineageCount`: from one lineage, the lineage count at a time has a geometric law.
-/

@[expose] public section

namespace WantedExt.Biology.BirthHybridizationPriorWanted

open MeasureTheory ProbabilityTheory ProbabilityTheory.MarkedJump
open scoped ENNReal NNReal

variable {birthRate : ℝ} {η : Measure ℝ}

private lemma measurableSet_split (k : ℕ) :
    MeasurableSet {e : Event | ∃ i < k, e = Sum.inl i} := by
  refine measurableSet_sum_iff.mpr ⟨MeasurableSet.of_discrete, ?_⟩
  convert MeasurableSet.empty
  ext
  simp

/-- Without hybridization the next event is a split of one of the `k` lineages. -/
private lemma ae_markLaw_zero_split (k : ℕ) :
    ∀ᵐ e ∂markLaw birthRate 0 η k, ∃ i < k, e = Sum.inl i := by
  change markLaw birthRate 0 η k {e | ∃ i < k, e = Sum.inl i}ᶜ = 0
  simp only [markLaw, zero_div, ENNReal.ofReal_zero, zero_smul, Finset.sum_const_zero, add_zero,
    sum_apply, smul_apply, smul_eq_mul,
    Measure.dirac_apply' _ (measurableSet_split k).compl]
  refine Finset.sum_eq_zero fun i hi => ?_
  rw [Set.indicator_of_notMem, mul_zero]
  exact fun h => h ⟨i, Finset.mem_range.mp hi, rfl⟩

/-- **Without hybridization every event is a split.** For a probability measure `η` and
`0 < birthRate`, with hybridization rate `0`, almost surely every event of the birth–hybridization
history started from `k ≥ 1` lineages is a split of a lineage present before it. -/
theorem ae_historyLaw_split [IsProbabilityMeasure η] (hb : 0 < birthRate) {k : ℕ} (hk : 1 ≤ k) :
    ∀ᵐ ω ∂historyLaw birthRate 0 η k, ∀ n, ∃ i < chain countStep k ω n, (ω n).2 = Sum.inl i := by
  have := isProbabilityMeasure_eventLaw (η := η) hb le_rfl
  refine (ae_pathLaw_forall (m := eventLaw birthRate 0 η) (eventRate_pos hb le_rfl)
    measurable_countStep (p := fun k j => ∃ i < max k 1, j.2 = Sum.inl i) (fun k => ?_)
    (fun k => ?_) k).mono fun ω h n => ?_
  · exact (measurableSet_split (max k 1)).preimage measurable_snd
  · have := isProbabilityMeasure_expMeasure (eventRate_pos hb (le_refl (0 : ℝ)) k)
    exact (measurePreserving_snd (μ := expMeasure (eventRate birthRate 0 k))
      (ν := eventLaw birthRate 0 η k)).quasiMeasurePreserving.ae (ae_markLaw_zero_split _)
  · have h1 := h n
    rwa [max_eq_left (one_le_chain hk ω n)] at h1

/-- **Counting splits.** Along a history started from `k ≥ 1` lineages whose events are splits of
lineages present before them, there are `k + n` lineages after `n` events. -/
theorem chain_eq_add_of_splits {k : ℕ} (hk : 1 ≤ k) {ω : History}
    (hω : ∀ n, ∃ i < chain countStep k ω n, (ω n).2 = Sum.inl i) (n : ℕ) :
    chain countStep k ω n = k + n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    obtain ⟨i, hi, h⟩ := hω n
    rw [ih] at hi
    rw [chain, ih, h, countStep_inl hi (by omega), add_assoc]

/-- The renewal integral of the Yule law: the first split at rate `k * birthRate`, then `n` splits
from `k + 1` lineages in the remaining time. -/
private lemma lintegral_yule (hb : 0 < birthRate) {k : ℕ} (hk : 1 ≤ k) (n : ℕ) {t : ℝ}
    (ht : 0 ≤ t) :
    ∫⁻ s, (Set.Iic t).indicator (fun s => ENNReal.ofReal (((k + 1 + n - 1).choose n : ℝ) *
        Real.exp (-(((k + 1 : ℕ) : ℝ) * birthRate * (t - s))) *
        (1 - Real.exp (-(birthRate * (t - s)))) ^ n)) s ∂expMeasure ((k : ℝ) * birthRate) =
      ENNReal.ofReal (((k + (n + 1) - 1).choose (n + 1) : ℝ) *
        Real.exp (-((k : ℝ) * birthRate * t)) * (1 - Real.exp (-(birthRate * t))) ^ (n + 1)) := by
  have hr : 0 < (k : ℝ) * birthRate := mul_pos (by exact_mod_cast hk) hb
  have := isProbabilityMeasure_expMeasure hr
  set C : ℝ := ((k + 1 + n - 1).choose n : ℝ) with hC
  set C' : ℝ := ((k + (n + 1) - 1).choose (n + 1) : ℝ) with hC'
  have hCC : (k : ℝ) * C = (n + 1) * C' := by
    have h := Nat.choose_succ_right_eq (k + n) n
    rw [show k + n - n = k by omega] at h
    rw [hC, hC', show k + 1 + n - 1 = k + n by omega, show k + (n + 1) - 1 = k + n by omega]
    have h' : ((k + n).choose (n + 1) : ℝ) * (n + 1) = (k + n).choose n * k := by
      exact_mod_cast h
    linarith
  set φ : ℝ → ℝ := fun s => C * Real.exp (-(((k + 1 : ℕ) : ℝ) * birthRate * (t - s))) *
    (1 - Real.exp (-(birthRate * (t - s)))) ^ n with hφ
  have hC0 : 0 ≤ C := Nat.cast_nonneg _
  have hφc : Continuous φ := by fun_prop
  have hle : ∀ s ≤ t, 0 ≤ φ s ∧ φ s ≤ C := by
    intro s hs
    have hs' : 0 ≤ t - s := sub_nonneg.mpr hs
    have h1 : Real.exp (-(birthRate * (t - s))) ≤ 1 :=
      Real.exp_le_one_iff.mpr (neg_nonpos.mpr (by positivity))
    have h2 := Real.exp_pos (-(birthRate * (t - s)))
    have h3 : Real.exp (-(((k + 1 : ℕ) : ℝ) * birthRate * (t - s))) ≤ 1 :=
      Real.exp_le_one_iff.mpr (neg_nonpos.mpr (by positivity))
    have h4 : (1 - Real.exp (-(birthRate * (t - s)))) ^ n ≤ 1 :=
      pow_le_one₀ (by linarith) (by linarith)
    have h5 : 0 ≤ (1 - Real.exp (-(birthRate * (t - s)))) ^ n := pow_nonneg (by linarith) _
    refine ⟨by positivity, ?_⟩
    calc φ s ≤ C * 1 * 1 := by
          simp only [hφ]
          gcongr
      _ = C := by ring
  have hψ0 : ∀ s, 0 ≤ (Set.Iic t).indicator φ s := fun s =>
    Set.indicator_nonneg (fun s hs => (hle s hs).1) s
  have hψ : Integrable ((Set.Iic t).indicator φ) (expMeasure ((k : ℝ) * birthRate)) := by
    refine Integrable.of_bound ((hφc.measurable.indicator measurableSet_Iic).aestronglyMeasurable)
      C (ae_of_all _ fun s => ?_)
    rw [Real.norm_of_nonneg (hψ0 s)]
    by_cases hs : s ∈ Set.Iic t
    · rw [Set.indicator_of_mem hs]
      exact (hle s hs).2
    · rwa [Set.indicator_of_notMem hs]
  have h1 : ∀ s, (Set.Iic t).indicator (fun s => ENNReal.ofReal (φ s)) s =
      ENNReal.ofReal ((Set.Iic t).indicator φ s) := by
    intro s
    by_cases hs : s ∈ Set.Iic t <;> simp [hs]
  refine (lintegral_congr h1).trans ?_
  rw [← ofReal_integral_eq_lintegral_ofReal hψ (ae_of_all _ hψ0),
    integral_expMeasure_eq_setIntegral hr]
  congr 1
  have h2 : ∀ s, (k : ℝ) * birthRate * Real.exp (-((k : ℝ) * birthRate * s)) *
      (Set.Iic t).indicator φ s = (Set.Iic t).indicator
        (fun s => (k : ℝ) * birthRate * Real.exp (-((k : ℝ) * birthRate * s)) * φ s) s := by
    intro s
    by_cases hs : s ∈ Set.Iic t <;> simp [hs]
  simp_rw [h2]
  rw [setIntegral_indicator measurableSet_Iic, Set.Ioi_inter_Iic,
    ← intervalIntegral.integral_of_le ht]
  -- the antiderivative
  have hderiv : ∀ s, HasDerivAt (fun s => -(C' * Real.exp (-((k : ℝ) * birthRate * t)) *
      (1 - Real.exp (-(birthRate * (t - s)))) ^ (n + 1)))
      ((k : ℝ) * birthRate * Real.exp (-((k : ℝ) * birthRate * s)) * φ s) s := by
    intro s
    have h3 : HasDerivAt (fun s => 1 - Real.exp (-(birthRate * (t - s))))
        (-(Real.exp (-(birthRate * (t - s))) * birthRate)) s := by
      have := ((((hasDerivAt_id s).const_sub t).const_mul birthRate).neg.exp).const_sub 1
      simpa using this
    have h4 := ((h3.pow (n + 1)).const_mul (C' * Real.exp (-((k : ℝ) * birthRate * t)))).neg
    refine h4.congr_deriv ?_
    have h5 : Real.exp (-((k : ℝ) * birthRate * s)) *
        Real.exp (-(((k + 1 : ℕ) : ℝ) * birthRate * (t - s))) =
        Real.exp (-((k : ℝ) * birthRate * t)) * Real.exp (-(birthRate * (t - s))) := by
      rw [← Real.exp_add, ← Real.exp_add]
      congr 1
      push_cast
      ring
    simp only [hφ, Nat.add_sub_cancel, Nat.cast_add, Nat.cast_one]
    calc _ = ((n + 1) * C') * birthRate * (1 - Real.exp (-(birthRate * (t - s)))) ^ n *
          (Real.exp (-((k : ℝ) * birthRate * t)) * Real.exp (-(birthRate * (t - s)))) := by ring
      _ = _ := by
        rw [← h5, ← hCC]
        push_cast
        ring
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun s _ => hderiv s)
    ((by fun_prop : Continuous fun s => (k : ℝ) * birthRate *
      Real.exp (-((k : ℝ) * birthRate * s)) * φ s).intervalIntegrable _ _)]
  simp

/-- **Law of the number of splits.** For a probability measure `η`, `0 < birthRate`, `1 ≤ k` and
`0 ≤ t`, with hybridization rate `0`, the birth–hybridization history started from `k` lineages has
exactly `n` events by time `t` (the `n`-th event comes at or before `t` and the next one after `t`)
with probability

$$\binom{k + n - 1}{n}\,e^{-k\lambda t}\,(1 - e^{-\lambda t})^n,$$

where `λ` is `birthRate`. -/
theorem historyLaw_jumpTime [IsProbabilityMeasure η] (hb : 0 < birthRate) (n : ℕ) {k : ℕ}
    (hk : 1 ≤ k) {t : ℝ} (ht : 0 ≤ t) :
    historyLaw birthRate 0 η k {ω | jumpTime ω n ≤ t ∧ t < jumpTime ω (n + 1)} =
      ENNReal.ofReal (((k + n - 1).choose n : ℝ) * Real.exp (-((k : ℝ) * birthRate * t)) *
        (1 - Real.exp (-(birthRate * t))) ^ n) := by
  have := isProbabilityMeasure_eventLaw (η := η) hb le_rfl
  have hr := eventRate_pos hb (le_refl (0 : ℝ))
  have := isMarkovKernel_pathLaw (m := eventLaw birthRate 0 η) hr measurable_countStep
  have hrk : ∀ {k : ℕ}, 1 ≤ k → eventRate birthRate 0 k = (k : ℝ) * birthRate := fun hk => by
    rw [eventRate, max_eq_left hk, totalRate, mul_zero, add_zero]
  induction n generalizing k t with
  | zero =>
    have h := pathLaw_delay (m := eventLaw birthRate 0 η) hr measurable_countStep k ht
      MeasurableSet.univ
    rw [measure_univ, mul_one, hrk hk] at h
    simp only [Nat.choose_zero_right, Nat.cast_one, one_mul, pow_zero, mul_one]
    rw [← h]
    refine congrArg _ (Set.ext fun ω => ?_)
    simp only [Set.mem_ofPred_eq, jumpTime_zero, jumpTime_succ, zero_add, Set.mem_univ, and_true]
    exact and_iff_right ht
  | succ n ih =>
    set A : Set History := {ω | jumpTime ω (n + 1) ≤ t ∧ t < jumpTime ω (n + 1 + 1)} with hA
    have hAm : MeasurableSet A :=
      (measurableSet_le (measurable_jumpTime _) measurable_const).inter
        (measurableSet_lt measurable_const (measurable_jumpTime _))
    obtain ⟨Φ, hΦ⟩ : ∃ Φ : ℕ → ℝ → ℝ≥0∞, Φ = fun k' u =>
      ENNReal.ofReal (((k' + n - 1).choose n : ℝ) * Real.exp (-((k' : ℝ) * birthRate * u)) *
        (1 - Real.exp (-(birthRate * u))) ^ n) := ⟨_, rfl⟩
    have h1 : ∀ j : Jump, pathLaw (eventRate birthRate 0) (eventLaw birthRate 0 η) countStep
        (countStep k j.2) {ω | cons j ω ∈ A} =
        (Set.Iic t).indicator (fun s => Φ (countStep k j.2) (t - s)) j.1 := by
      intro j
      have hset : {ω | cons j ω ∈ A} =
          {ω | jumpTime ω n ≤ t - j.1 ∧ t - j.1 < jumpTime ω (n + 1)} := by
        ext ω
        simp only [hA, Set.mem_ofPred_eq, jumpTime_cons_succ]
        constructor <;> rintro ⟨h1, h2⟩ <;> constructor <;> linarith
      rw [hset]
      by_cases hj : j.1 ≤ t
      · rw [Set.indicator_of_mem (Set.mem_Iic.mpr hj), hΦ]
        exact ih (one_le_countStep k j.2) (sub_nonneg.mpr hj)
      · rw [Set.indicator_of_notMem (mt Set.mem_Iic.mp hj)]
        refine measure_eq_zero_iff_ae_notMem.mpr ?_
        filter_upwards [ae_pathLaw_pos hr measurable_countStep _] with ω hω h
        have h2 := jumpTime_le_jumpTime hω (Nat.zero_le n)
        rw [jumpTime_zero] at h2
        linarith [h.1]
    have hΦm : Measurable fun p : ℕ × ℝ => Φ p.1 p.2 :=
      measurable_from_prod_countable_right fun k' => by
        simp only [hΦ]
        fun_prop
    have h2 : Measurable fun j : Jump =>
        (Set.Iic t).indicator (fun s => Φ (countStep k j.2) (t - s)) j.1 := by
      refine Measurable.ite (measurableSet_le measurable_fst measurable_const) ?_ measurable_const
      have h3 : Measurable fun j : Jump => (countStep k j.2, t - j.1) :=
        ((measurable_countStep k).comp measurable_snd).prodMk (measurable_const.sub measurable_fst)
      exact hΦm.comp h3
    have hrk' : totalRate birthRate 0 k = (k : ℝ) * birthRate := by simp [totalRate]
    have hk0 : (k : ℝ) * birthRate ≠ 0 := (mul_pos (by exact_mod_cast hk) hb).ne'
    rw [historyLaw, pathLaw_apply hr measurable_countStep k hAm]
    simp_rw [h1]
    rw [lintegral_stepLaw _ k h2, eventLaw, max_eq_left hk]
    dsimp only
    rw [lintegral_markLaw_countStep hk hb le_rfl fun k' => ∫⁻ s, (Set.Iic t).indicator
      (fun s => Φ k' (t - s)) s ∂expMeasure (eventRate birthRate 0 k), hrk', div_self hk0,
      ENNReal.ofReal_one, one_mul, mul_zero, zero_div, ENNReal.ofReal_zero, zero_mul, add_zero,
      hrk hk, hΦ]
    exact lintegral_yule hb hk n ht

/-- **Yule law.** For a probability measure `η` and `0 < birthRate`, with hybridization rate `0`,
the lineage count at an elapsed time `t ≥ 0` of the birth–hybridization history started from one
lineage is geometric with success probability `exp (-birthRate * t)`: it is `k ≥ 1` with probability
`exp (-birthRate * t) * (1 - exp (-birthRate * t)) ^ (k - 1)`. -/
theorem historyLaw_real_lineageCount [IsProbabilityMeasure η] (hb : 0 < birthRate) {t : ℝ}
    (ht : 0 ≤ t) {k : ℕ} (hk : 1 ≤ k) :
    (historyLaw birthRate 0 η 1).real {ω | lineageCount ω t = k} =
      Real.exp (-birthRate * t) * (1 - Real.exp (-birthRate * t)) ^ (k - 1) := by
  have := isProbabilityMeasure_eventLaw (η := η) hb le_rfl
  obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le hk
  have h1 : historyLaw birthRate 0 η 1 {ω | lineageCount ω t = 1 + n} =
      historyLaw birthRate 0 η 1 {ω | jumpTime ω n ≤ t ∧ t < jumpTime ω (n + 1)} := by
    refine measure_congr (Filter.eventuallyEqSet_iff.mpr ?_)
    filter_upwards [ae_pathLaw_pos (m := eventLaw birthRate 0 η) (eventRate_pos hb le_rfl)
      measurable_countStep 1, ae_historyLaw_split hb le_rfl, ae_historyLaw_tendsto hb le_rfl 1]
      with ω hω hs hT
    have h2 : lineageCount ω t = 1 + jumpCount ω t := by
      rw [lineageCount_eq_path]
      exact chain_eq_add_of_splits le_rfl hs _
    rw [h2, ← jumpCount_eq_iff_of_pos hω hT ht]
    omega
  have hexp : Real.exp (-birthRate * t) ≤ 1 :=
    Real.exp_le_one_iff.mpr (by nlinarith)
  rw [measureReal_def, h1, historyLaw_jumpTime hb n le_rfl ht, show 1 + n - 1 = n by omega,
    Nat.choose_self, Nat.cast_one, one_mul, one_mul, ← neg_mul,
    ENNReal.toReal_ofReal (mul_nonneg (Real.exp_pos _).le (pow_nonneg (by linarith) n))]

end WantedExt.Biology.BirthHybridizationPriorWanted
