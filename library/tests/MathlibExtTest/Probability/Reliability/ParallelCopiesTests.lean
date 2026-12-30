/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.Probability.Reliability.ParallelCopies
import Mathlib.Probability.Independence.InfinitePi

/-!
# Copies of a task run at the same time: tests

Two exponential copies; three copies of a task of constant length; two copies of a task that
takes `1` with probability `9/10` and `1000` with probability `1/10`, which save work although
the condition of the theorem fails; and rounds of two attempts that are each right with
probability `1/2`, and rounds of attempts that are always right.
-/

namespace MathlibExtTest.Probability.ParallelCopies

open MeasureTheory ProbabilityTheory Set MathlibExt.Probability.ParallelCopies
open scoped ENNReal

/-- **For two independent exponential copies of rate `r > 0`, the mean first completion time is
`1/(2r)` and mean total work is `1/r`.** The copies are the coordinates of the product of two
exponential laws. -/
theorem exponential_two_copies {r : ℝ} (hr : 0 < r) :
    let _ : IsProbabilityMeasure (expMeasure r) := isProbabilityMeasure_expMeasure hr
    ∫ x, firstEnd (fun (i : Fin 2) (x : Fin 2 → ℝ) => x i) x
        ∂Measure.pi (fun _ => expMeasure r) = (2 * r)⁻¹ ∧
      2 * ∫ x, firstEnd (fun (i : Fin 2) (x : Fin 2 → ℝ) => x i) x
        ∂Measure.pi (fun _ => expMeasure r) = r⁻¹ := by
  intro _
  have h := exponential_copies (k := 2) (P := Measure.pi fun _ => expMeasure r) hr
    (T := fun (i : Fin 2) (x : Fin 2 → ℝ) => x i) (fun i => measurable_pi_apply i)
    (fun i => by exact (measurePreserving_eval (fun _ : Fin 2 => expMeasure r) i).hasLaw)
    (iIndepFun_pi (X := fun _ (y : ℝ) => y) fun _ => aemeasurable_id)
  obtain ⟨-, h1, h2, h3⟩ := h
  push_cast at h1 h2
  exact ⟨h1, h2.trans h3⟩

/-- **Three copies of a task that always takes `5` use the work `15`: three times the work of
one attempt, and no time is saved.** -/
theorem constant_three_copies {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] :
    ∫ ω, firstEnd (fun (_ : Fin 3) (_ : Ω) => (5 : ℝ)) ω ∂P = 5 ∧
      3 * ∫ ω, firstEnd (fun (_ : Fin 3) (_ : Ω) => (5 : ℝ)) ω ∂P = 15 := by
  have hlaw : ∀ _ : Fin 3, HasLaw (fun _ : Ω => (5 : ℝ)) (Measure.dirac 5) P := fun _ =>
    ⟨aemeasurable_const, by rw [Measure.map_const, measure_univ, one_smul]⟩
  obtain ⟨h1, -⟩ := constant_copies (k := 3) (τ := 5) hlaw
  exact ⟨h1, by rw [h1]; norm_num⟩

-- The law of a task that takes `1` with probability `9/10` and `1000` with probability `1/10`.
@[nolint docBlame]
noncomputable def twoValued : Measure ℝ :=
  ENNReal.ofReal (9 / 10) • Measure.dirac 1 + ENNReal.ofReal (1 / 10) • Measure.dirac 1000

-- The two-valued law is a probability law.
@[nolint docBlame]
instance : IsProbabilityMeasure twoValued := by
  constructor
  simp only [twoValued, add_apply, smul_apply, Measure.dirac_apply_of_mem
    (mem_univ _), smul_eq_mul, mul_one]
  rw [← ENNReal.ofReal_add (by norm_num) (by norm_num)]
  norm_num

-- The survival function of the two-valued law.
@[nolint docBlame]
theorem twoValued_survival (t : ℝ) :
    twoValued.real (Ioi t) = (Iio 1).indicator (fun _ => 9 / 10) t +
      (Iio 1000).indicator (fun _ => 1 / 10) t := by
  have h : twoValued (Ioi t) = ENNReal.ofReal ((Iio 1).indicator (fun _ => 9 / 10) t +
      (Iio 1000).indicator (fun _ => 1 / 10) t) := by
    simp only [twoValued, add_apply, smul_apply, smul_eq_mul,
      Measure.dirac_apply' _ measurableSet_Ioi, indicator, mem_Ioi, mem_Iio, Pi.one_apply]
    split_ifs <;> first
      | (exfalso; linarith)
      | (simp only [mul_one, mul_zero, add_zero, zero_add]
         rw [← ENNReal.ofReal_add] <;> norm_num)
      | simp
  rw [measureReal_def, h, ENNReal.toReal_ofReal]
  simp only [indicator]
  split_ifs <;> norm_num

/-- **For two independent copies of the two-valued task the mean first completion time is `1099/100`
and mean total work is `1099/50`, less than `1009/10` for one attempt, although `S(1) = 1/10 <
S(1/2)² = 1`.** Here `S(t)` is the probability that one attempt takes longer than `t`. -/
theorem two_valued_copies :
    2 * ∫ x, firstEnd (fun (i : Fin 2) (x : Fin 2 → ℝ) => x i) x
        ∂Measure.pi (fun _ => twoValued) = 1099 / 50 ∧
      ∫ x, x ∂twoValued = 1009 / 10 ∧
      twoValued.real (Ioi (1 / 2 + 1 / 2)) <
        twoValued.real (Ioi (1 / 2)) * twoValued.real (Ioi (1 / 2)) := by
  have hpos : ∀ᵐ x ∂twoValued, 0 ≤ x := by
    rw [ae_iff]
    simp only [not_le]
    change twoValued (Iio 0) = 0
    simp [twoValued, Measure.dirac_apply' _ measurableSet_Iio, indicator]
  have hint : Integrable (fun x => x) twoValued := by
    rw [twoValued]
    refine (Integrable.smul_measure ?_ ENNReal.ofReal_ne_top).add_measure
      (Integrable.smul_measure ?_ ENNReal.ofReal_ne_top) <;> exact integrable_dirac (by simp)
  have h := (first_copy_to_end (k := 2) (P := Measure.pi fun _ => twoValued)
    (T := fun (i : Fin 2) (x : Fin 2 → ℝ) => x i) (fun i => measurable_pi_apply i)
    (fun i => by exact (measurePreserving_eval (fun _ : Fin 2 => twoValued) i).hasLaw)
    (iIndepFun_pi (X := fun _ (y : ℝ) => y) fun _ => aemeasurable_id)).2 hpos hint
  obtain ⟨-, hE, -⟩ := h
  have hsq : ∀ t ∈ Ioi (0 : ℝ), twoValued.real (Ioi t) ^ 2 =
      (Iio 1).indicator (fun _ => 99 / 100) t + (Iio 1000).indicator (fun _ => 1 / 100) t := by
    intro t _
    rw [twoValued_survival]
    simp only [indicator, mem_Iio]
    split_ifs with h1 h2 h2
    · norm_num
    · exact absurd (h1.trans (by norm_num)) h2
    · norm_num
    · norm_num
  have hI : ∀ b c : ℝ, IntegrableOn ((Iio b).indicator fun _ => c) (Ioi 0) := by
    intro b c
    rw [IntegrableOn, integrable_indicator_iff measurableSet_Iio, IntegrableOn,
      Measure.restrict_restrict measurableSet_Iio, Iio_inter_Ioi]
    exact integrableOn_const (by simp [Real.volume_Ioo])
  have hS2 : ∫ t in Ioi 0, twoValued.real (Ioi t) ^ 2 = 1099 / 100 := by
    rw [setIntegral_congr_fun measurableSet_Ioi hsq, integral_add (hI 1 _) (hI 1000 _),
      setIntegral_indicator measurableSet_Iio, setIntegral_indicator measurableSet_Iio,
      setIntegral_const, setIntegral_const, Ioi_inter_Iio, Ioi_inter_Iio,
      Real.volume_real_Ioo_of_le (by norm_num), Real.volume_real_Ioo_of_le (by norm_num)]
    norm_num
  refine ⟨by rw [hE, hS2]; norm_num, ?_, ?_⟩
  · rw [twoValued, integral_add_measure, integral_smul_measure, integral_smul_measure,
      integral_dirac, integral_dirac, ENNReal.toReal_ofReal (by norm_num),
      ENNReal.toReal_ofReal (by norm_num)]
    · norm_num
    all_goals exact (integrable_dirac (by simp)).smul_measure ENNReal.ofReal_ne_top
  · rw [twoValued_survival, twoValued_survival]
    simp only [indicator, mem_Iio]
    norm_num

-- A fair coin on `Bool`.
@[nolint docBlame]
noncomputable def coin : Measure Bool :=
  ENNReal.ofReal (1 / 2) • Measure.dirac true + ENNReal.ofReal (1 / 2) • Measure.dirac false

-- The fair coin is a probability law.
@[nolint docBlame]
instance : IsProbabilityMeasure coin := by
  constructor
  simp only [coin, add_apply, smul_apply, Measure.dirac_apply_of_mem
    (mem_univ _), smul_eq_mul, mul_one]
  rw [← ENNReal.ofReal_add (by norm_num) (by norm_num)]
  norm_num

/-- **With attempts right with probability `1/2`, independently, rounds of two attempts use
`8/3` attempts on average, between `2` and `2 + 1 = 3`.** The attempts are the coordinates of
the product of fair coins on `ℕ → Bool`, `true` meaning right. -/
theorem rounds_of_two_halves :
    ∫⁻ ω, attemptsInRounds 2 (fun j (ω : ℕ → Bool) => ω j) ω
        ∂Measure.infinitePi (fun _ => coin) = ENNReal.ofReal (8 / 3) ∧
      (2 : ℝ) ≤ 8 / 3 ∧ (8 / 3 : ℝ) ≤ 3 := by
  have hW : ∀ j, (Measure.infinitePi fun _ : ℕ => coin).real {ω | ω j = true} = 1 / 2 := by
    intro j
    have h := map_measureReal_apply (μ := Measure.infinitePi fun _ : ℕ => coin)
      (measurable_pi_apply j) (measurableSet_singleton true)
    rw [Measure.infinitePi_map_eval] at h
    change _ = (Measure.infinitePi fun _ : ℕ => coin).real {ω | ω j = true} at h
    rw [← h, measureReal_def]
    simp [coin, Measure.dirac_apply' _ (measurableSet_singleton true)]
  obtain ⟨h1, -, -⟩ := rounds_of_attempts (W := fun j (ω : ℕ → Bool) => ω j)
    (fun j => measurable_pi_apply j)
    (iIndepFun_infinitePi (X := fun _ (b : Bool) => b) fun _ => measurable_id)
    (p := 1 / 2) (by norm_num) hW (k := 2) (by norm_num)
  refine ⟨?_, by norm_num, by norm_num⟩
  rw [h1]
  norm_num

/-- **When every attempt is right, rounds of `k ≥ 1` attempts use exactly `k` attempts: `k − 1`
more than one attempt, the most that the bound `1/p + k − 1` allows for `p = 1`.** -/
theorem rounds_always_right {k : ℕ} (hk : 1 ≤ k) :
    ∫⁻ ω, attemptsInRounds k (fun j (ω : ℕ → Bool) => ω j) ω
        ∂Measure.infinitePi (fun _ => Measure.dirac true) = k ∧
      (k : ℝ) / (1 - (1 - 1) ^ k) = 1 / 1 + (k - 1) := by
  have hW : ∀ j, (Measure.infinitePi fun _ : ℕ => Measure.dirac true).real
      {ω | ω j = true} = 1 := by
    intro j
    have h := map_measureReal_apply (μ := Measure.infinitePi fun _ : ℕ => Measure.dirac true)
      (measurable_pi_apply j) (measurableSet_singleton true)
    rw [Measure.infinitePi_map_eval] at h
    change _ = (Measure.infinitePi fun _ : ℕ => Measure.dirac true).real {ω | ω j = true} at h
    rw [← h]
    simp
  obtain ⟨h1, -, -⟩ := rounds_of_attempts (W := fun j (ω : ℕ → Bool) => ω j)
    (fun j => measurable_pi_apply j)
    (iIndepFun_infinitePi (X := fun _ (b : Bool) => b) fun _ => measurable_id)
    (p := 1) one_pos hW hk
  have hk0 : k ≠ 0 := by omega
  refine ⟨?_, by simp [hk0]⟩
  rw [h1]
  simp [hk0]

end MathlibExtTest.Probability.ParallelCopies
