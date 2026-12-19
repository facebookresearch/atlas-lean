/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Probability.Renewal.Process
import Mathlib.MeasureTheory.Integral.Lebesgue.Countable
import Mathlib.Probability.Distributions.Bernoulli
import Mathlib.Probability.Distributions.Geometric
import Mathlib.Probability.HasLawExists
import Mathlib.Probability.Independence.InfinitePi
import Mathlib.Tactic.NormNum

open Filter MeasureTheory ProbabilityTheory ProbabilityTheory.PoissonProcess Set
open scoped ENNReal NNReal

private noncomputable def twoGaps : RenewalProcess
    (Measure.infinitePi (fun _ : ℕ ↦ Measure.dirac ())) where
  gap _ _ := 2
  measurable_gap _ := measurable_const
  gap_nonneg _ _ := by norm_num
  indep_gap := iIndepFun_infinitePi (X := fun _ (_ : Unit) ↦ (2 : ℝ)) fun _ ↦ measurable_const
  identDistrib_gap _ := IdentDistrib.refl aemeasurable_const
  measure_gap_pos := by simp

-- The first three epochs are 0, 2, 4; by time 3 only the first renewal has occurred.
example : arrivalTime twoGaps.gap 0 (fun _ ↦ ()) = 0 := arrivalTime_zero _ _

private theorem twoGaps_epochs (n : ℕ) : arrivalTime twoGaps.gap n (fun _ ↦ ()) = 2 * (n : ℝ) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [arrivalTime_succ, ih, Nat.cast_succ, mul_add, mul_one]
    rfl

example : arrivalTime twoGaps.gap 2 (fun _ ↦ ()) = 4 := by
  norm_num [twoGaps_epochs]

example : count twoGaps.gap 3 (fun _ ↦ ()) = 1 := by
  apply count_of_gap _ _ _ (twoGaps.gap_nonneg · _) 1
  norm_num [twoGaps_epochs]

example : Tendsto (fun n ↦ arrivalTime twoGaps.gap n (fun _ ↦ ())) atTop atTop := by
  simpa only [twoGaps_epochs] using Tendsto.const_mul_atTop (by norm_num : (0 : ℝ) < 2)
    (tendsto_natCast_atTop_atTop (R := ℝ))

-- The concrete real integral of the constant gap is 2, so the rate is 1/2.
example : twoGaps.IsPositiveRecurrent ∧ twoGaps.rate = 1 / 2 := by
  have h : Integrable (twoGaps.gap 0) (Measure.infinitePi fun _ : ℕ ↦ Measure.dirac ()) :=
    integrable_const (2 : ℝ)
  refine ⟨(twoGaps.isPositiveRecurrent_iff_integrable).2 h, ?_⟩
  rw [twoGaps.rate_eq_inv_toReal_meanGap, twoGaps.meanGap_eq_of_integrable h]
  simp only [twoGaps, integral_const, probReal_univ, one_smul]
  norm_num

-- This is a path fixture, not a purported i.i.d. law: S₀ = S₁ = S₂ = 0, S₃ = 1, S₄ = 2.
private def zeroThenOne (n : ℕ) (_ : Unit) : ℝ := if n < 2 then 0 else 1

private theorem zeroThenOne_nonneg (n : ℕ) : 0 ≤ zeroThenOne n () := by
  unfold zeroThenOne
  split <;> norm_num

private theorem zeroThenOne_epochs (n : ℕ) : arrivalTime zeroThenOne n () = (n - 2 : ℕ) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [arrivalTime_succ, ih, zeroThenOne]
    split_ifs with h
    · have h₁ : n - 2 = 0 := by omega
      have h₂ : n + 1 - 2 = 0 := by omega
      simp [h₁, h₂]
    · rw [show n + 1 - 2 = (n - 2) + 1 by omega, Nat.cast_add, Nat.cast_one]

example : count zeroThenOne 0 () = 2 := by
  apply count_of_gap _ _ _ zeroThenOne_nonneg 2
  norm_num [zeroThenOne_epochs]

example : count zeroThenOne 1 () = 3 := by
  apply count_of_gap _ _ _ zeroThenOne_nonneg 3
  norm_num [zeroThenOne_epochs]

-- For the exceptional, nondiverging all-zero path, there are infinitely many arrival indices.
example : count (fun _ (_ : Unit) ↦ (0 : ℝ)) 0 () = 0 := by
  have h (n : ℕ) : arrivalTime (fun _ (_ : Unit) ↦ (0 : ℝ)) n () = 0 := by
    induction n with
    | zero => exact arrivalTime_zero _ _
    | succ n ih => rw [arrivalTime_succ, ih, add_zero]
  apply count_eq_zero_of_infinite
  simpa only [h, NNReal.coe_zero, le_refl, Set.ofPred_true] using
    (Set.infinite_univ : (univ : Set ℕ).Infinite)

private noncomputable def half : unitInterval := ⟨1 / 2, by constructor <;> norm_num⟩

local notation "coinTosses" => Measure.infinitePi (fun _ : ℕ ↦ bernoulliMeasure true false half)

private def coinGap (b : Bool) : ℝ := if b then 1 else 0

private theorem coinGap_hasLaw (n : ℕ) :
    HasLaw (fun ω : ℕ → Bool ↦ coinGap (ω n)) (bernoulliMeasure (1 : ℝ) 0 half) coinTosses := by
  have hmap : HasLaw coinGap (bernoulliMeasure (1 : ℝ) 0 half)
      (bernoulliMeasure true false half) := by
    refine ⟨(measurable_of_countable _).aemeasurable, ?_⟩
    simpa only [show coinGap true = 1 from rfl, show coinGap false = 0 from rfl] using
      map_bernoulliMeasure true false coinGap half
  exact hmap.fun_comp
    (measurePreserving_eval_infinitePi (fun _ : ℕ ↦ bernoulliMeasure true false half) n).hasLaw

private noncomputable def fairGaps : RenewalProcess coinTosses where
  gap n ω := coinGap (ω n)
  measurable_gap n := (measurable_of_countable coinGap).comp (measurable_pi_apply n)
  gap_nonneg n ω := by cases ω n <;> norm_num [coinGap]
  indep_gap := iIndepFun_infinitePi (X := fun _ ↦ coinGap) fun _ ↦ measurable_of_countable _
  identDistrib_gap n := (coinGap_hasLaw n).identDistrib (coinGap_hasLaw 0)
  measure_gap_pos := by
    rw [(coinGap_hasLaw 0).measure_eq (p := fun x : ℝ ↦ 0 < x) measurableSet_Ioi]
    change 0 < bernoulliMeasure (1 : ℝ) 0 half (Ioi 0)
    rw [bernoulliMeasure_apply_of_mem_of_notMem half measurableSet_Ioi
      (by norm_num : (1 : ℝ) ∈ Ioi 0) (by simp : (0 : ℝ) ∉ Ioi 0), ENNReal.coe_nnreal_eq]
    change 0 < ENNReal.ofReal (1 / 2)
    positivity

-- The first interarrival really has an atom of mass 1/2 at zero.
example : coinTosses {ω | fairGaps.gap 0 ω = 0} = ENNReal.ofReal (1 / 2) := by
  change coinTosses {ω | coinGap (ω 0) = 0} = _
  rw [(coinGap_hasLaw 0).measure_eq (p := fun x : ℝ ↦ x = 0) (measurableSet_singleton 0)]
  change bernoulliMeasure (1 : ℝ) 0 half {0} = _
  rw [bernoulliMeasure_apply_of_notMem_of_mem half (measurableSet_singleton (0 : ℝ))
    (by norm_num : (1 : ℝ) ∉ ({0} : Set ℝ)) (by simp : (0 : ℝ) ∈ ({0} : Set ℝ)),
    ENNReal.coe_nnreal_eq]
  change ENNReal.ofReal (1 - (1 / 2 : ℝ)) = ENNReal.ofReal (1 / 2)
  congr 1
  norm_num

example : ∀ᵐ ω ∂coinTosses, Tendsto (fun n ↦ arrivalTime fairGaps.gap n ω) atTop atTop :=
  fairGaps.ae_tendsto_arrivalTime

-- The prefix 0,0,1 has S₀ = S₁ = S₂ = 0 and S₃ = 1, regardless of the remaining tosses.
example (ω : ℕ → Bool) (h₀ : ω 0 = false) (h₁ : ω 1 = false) (h₂ : ω 2 = true) :
    count fairGaps.gap 0 ω = 2 := by
  have hS₂ : arrivalTime fairGaps.gap (0 + 1 + 1) ω = 0 := by
    rw [arrivalTime_succ, arrivalTime_succ, arrivalTime_zero]
    norm_num [fairGaps, coinGap, h₀, h₁]
  have hS₃ : arrivalTime fairGaps.gap (0 + 1 + 1 + 1) ω = 1 := by
    rw [arrivalTime_succ, hS₂]
    norm_num [fairGaps, coinGap, h₂]
  apply count_of_gap _ _ _ (fairGaps.gap_nonneg · ω) 2
  rw [hS₂, hS₃]
  norm_num

-- For a geometric(1/2) variable K on ℕ, the expectation of 2^K has summands all equal to 1/2.
private theorem geometric_lintegral :
    (∫⁻ n : ℕ, ENNReal.ofReal (2 ^ n) ∂geometricMeasure half) = ⊤ := by
  have hhalf : half ≠ 0 := by
    intro h
    have h' := congrArg Subtype.val h
    norm_num [half] at h'
  rw [geometricMeasure_eq hhalf, lintegral_sum_measure]
  simp only [lintegral_smul_measure, lintegral_dirac, smul_eq_mul]
  have hterm (n : ℕ) :
      ENNReal.ofReal ((1 - half : ℝ) ^ n * half) * ENNReal.ofReal (2 ^ n) =
        ENNReal.ofReal (1 / 2) := by
    rw [← ENNReal.ofReal_mul (geometricMeasure_nonneg _ _), mul_right_comm, ← mul_pow]
    norm_num [half]
  simp_rw [hterm]
  exact ENNReal.tsum_const_eq_top_of_ne_zero (by positivity)

example : ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω) (_ : IsProbabilityMeasure P)
    (p : RenewalProcess P), p.IsNullRecurrent ∧ p.rate = 0 := by
  obtain ⟨Ω, _, P, X, hm, hl, hi, hP⟩ := exists_iid ℕ (geometricMeasure half)
  let d : ℕ → ℝ := fun n ↦ 2 ^ n
  have hd : Measurable d := measurable_of_countable _
  let p : RenewalProcess P :=
    ⟨fun n ω ↦ d (X n ω), fun n ↦ hd.comp (hm n), fun n ω ↦ by dsimp [d]; positivity,
      hi.comp (fun _ ↦ d) (fun _ ↦ hd), fun n ↦ ((hl n).identDistrib (hl 0)).comp hd, by
        have h : {ω | 0 < d (X 0 ω)} = univ := eq_univ_of_forall fun ω ↦ by dsimp [d]; positivity
        rw [h, measure_univ]
        exact zero_lt_one⟩
  have hmap : HasLaw d ((geometricMeasure half).map d) (geometricMeasure half) :=
    ⟨hd.aemeasurable, rfl⟩
  have hmean : p.meanGap = ⊤ := by
    rw [p.meanGap_eq_of_hasLaw (hmap.fun_comp (hl 0)),
      lintegral_map (f := ENNReal.ofReal) (by fun_prop) hd]
    exact geometric_lintegral
  have hrate : p.rate = 0 := by rw [p.rate_eq_inv_toReal_meanGap, hmean]; simp
  exact ⟨Ω, inferInstance, P, hP, p, p.rate_eq_zero_iff.mp hrate, hrate⟩

-- A client uses the renewal API without needing a separate exponential-law proof for each gap.
example {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    (p : RenewalProcess P) (h : HasLaw (p.gap 0) (expMeasure 2) P) :
    p.rate = (2 : ℝ≥0) ∧ IsPoissonProcess (count p.gap) 2 P :=
  p.rate_eq_and_isPoissonProcess_count (r := 2) (by positivity) h

-- Check the independent Poisson API's count law against the expected mean 2 · 3 = 6.
example {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    (p : RenewalProcess P) (h : ∀ n, HasLaw (p.gap n) (expMeasure 2) P) :
    HasLaw (count p.gap 3) (poissonMeasure 6) P := by
  have hcount := hasLaw_count (r := 2) (by positivity) h p.indep_gap (3 : ℝ≥0)
  simpa only [show (2 : ℝ≥0) * 3 = 6 by norm_num] using hcount
