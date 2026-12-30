/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import CSLibExt.MachineLearning.Bandit.BoltzmannExploration
import Mathlib.Analysis.PSeries

/-!
# Tests for Boltzmann exploration

* `detBandit`, `bernoulliBandit`: the two bandits of the theorems exist.
* Constant schedule $\eta = 0$ (uniform play after the first two rounds): the regret is
  $\Delta (1 + (n - 2)/2)$.
* Horizon $4$ with $\Delta = 1/2$ and $\eta_t = 2 \log t$: the regret is $19/24$.
* Logarithmic schedules $\eta_t = c \log t$: for every $c > 0$ the regret on the bandit with gap
  $\min(1, 1/(2c))$ is at least $\min(1, 1/(2c)) \sqrt n / 2$, and it is not bounded by
  $C (1 + \log n)$ for any constant $C$.
* For $c > 2$ the regret on the Bernoulli bandit grows linearly.
-/

open Finset MeasureTheory Cslib.MachineLearning.Bandit Cslib.MachineLearning.Bandit.Boltzmann
open scoped ENNReal

namespace CSLibExtTest.MachineLearning.Bandit.BoltzmannExploration

/-- The two-armed bandit with deterministic rewards `1` and `1 - Δ`. -/
noncomputable def detBandit (Δ : ℝ) : StochasticBandit 2 where
  law := ![Measure.dirac 1, Measure.dirac (1 - Δ)]
  isProbabilityMeasure_law i := by
    fin_cases i
    · simp only [Fin.zero_eta, Matrix.cons_val_zero]
      infer_instance
    · simp only [Fin.mk_one, Matrix.cons_val_one, Matrix.cons_val_fin_one]
      infer_instance

/-- The two-armed bandit with the reward `1/2` and a Bernoulli reward of mean `3/4`. -/
noncomputable def bernoulliBandit : StochasticBandit 2 where
  law := ![Measure.dirac (1 / 2), (1 / 4 : ℝ≥0∞) • Measure.dirac 0 + (3 / 4 : ℝ≥0∞) •
    Measure.dirac 1]
  isProbabilityMeasure_law i := by
    fin_cases i
    · simp only [Fin.zero_eta, Matrix.cons_val_zero]
      infer_instance
    · simp only [Fin.mk_one, Matrix.cons_val_one, Matrix.cons_val_fin_one]
      constructor
      simp only [add_apply, smul_apply, measure_univ, smul_eq_mul, mul_one]
      rw [ENNReal.div_add_div_same, show (1 : ℝ≥0∞) + 3 = 4 by norm_num]
      exact ENNReal.div_self (by norm_num) (by norm_num)

/-- **Uniform play.** With $\eta = 0$ the rule plays each arm with probability $1/2$ after the
first two rounds, and the regret on the bandit with deterministic rewards $1$ and $1 - \Delta$
after $n \ge 2$ rounds is $\Delta (1 + (n - 2)/2)$. -/
theorem uniform_play {Δ : ℝ} (hΔ : 0 < Δ) {n : ℕ} (hn : 2 ≤ n) :
    regret (detBandit Δ) (boltzmann fun _ => 0) n = Δ * (1 + ((n : ℝ) - 2) / 2) := by
  rw [(boltzmann_regret_slow (ν := detBandit Δ) hΔ rfl rfl _).1 n hn]
  simp only [zero_mul, Real.exp_zero, sum_const, Nat.card_Ico, nsmul_eq_mul]
  rw [Nat.cast_sub hn]
  ring

/-- **Horizon $4$.** With $\Delta = 1/2$ and $\eta_t = 2 \log t$, the regret after $4$ rounds is
$\frac12 (1 + \frac13 + \frac14) = 19/24$. -/
theorem four_rounds :
    regret (detBandit (1 / 2)) (boltzmann fun t => 2 * Real.log t) 4 = 19 / 24 := by
  rw [(boltzmann_regret_slow (ν := detBandit (1 / 2)) (by norm_num) rfl rfl _).1 4
    (by norm_num)]
  have e : ∀ t : ℕ, 0 < t → Real.exp (2 * Real.log t * (1 / 2)) = t := fun t ht => by
    rw [show 2 * Real.log t * (1 / 2) = Real.log t by ring,
      Real.exp_log (by exact_mod_cast ht)]
  simp only [Finset.sum_Ico_succ_top (by norm_num : 2 ≤ 2),
    Finset.sum_Ico_succ_top (by norm_num : 2 ≤ 3), Finset.Ico_self, sum_empty,
    e 2 (by norm_num), e 3 (by norm_num)]
  norm_num

/-- **Logarithmic schedules: a power of $n$.** For $\eta_t = c \log t$ with $c > 0$ and
$\Delta = \min(1, 1/(2c))$, the regret on the bandit with deterministic rewards $1$ and
$1 - \Delta$ (both in $[0, 1]$) is at least $\Delta \sqrt n / 2$ for every $n \ge 2$, and there is
no constant $C$ with regret at most $C (1 + \log n)$ for all $n \ge 2$. -/
theorem log_schedule {c : ℝ} (hc : 0 < c) :
    let Δ := min 1 (1 / (2 * c))
    (∀ n : ℕ, 2 ≤ n → Δ * √(n : ℝ) / 2 ≤
      regret (detBandit Δ) (boltzmann fun t => c * Real.log t) n) ∧
    ¬ ∃ C : ℝ, ∀ n : ℕ, 2 ≤ n →
      regret (detBandit Δ) (boltzmann fun t => c * Real.log t) n ≤ C * (1 + Real.log n) := by
  intro Δ
  have hΔ : 0 < Δ := lt_min one_pos (by positivity)
  have h2cΔ : 2 * c * Δ ≤ 1 := by
    calc 2 * c * Δ ≤ 2 * c * (1 / (2 * c)) :=
          mul_le_mul_of_nonneg_left (min_le_right _ _) (by positivity)
      _ = 1 := by field_simp
  have hlow := (boltzmann_regret_slow (ν := detBandit Δ) hΔ rfl rfl _).2 c h2cΔ
    (fun t _ => le_rfl)
  refine ⟨hlow, fun ⟨C, hC⟩ => ?_⟩
  -- Along `n = N ^ 4` the lower bound `Δ N² / 2` beats `C (1 + 4 log N) ≤ 5 |C| N`.
  set N : ℕ := ⌈10 * |C| / Δ⌉₊ + 2 with hN
  have hN2 : 2 ≤ N ^ 4 := by
    have : 2 ≤ N := by omega
    nlinarith [Nat.pow_le_pow_left this 4]
  have h1 := hlow (N ^ 4) hN2
  have h2 := hC (N ^ 4) hN2
  have hNpos : (1 : ℝ) ≤ N := by exact_mod_cast (by omega : 1 ≤ N)
  have hsqrt : √(((N ^ 4 : ℕ) : ℝ)) = (N : ℝ) ^ 2 := by
    rw [show (((N ^ 4 : ℕ) : ℝ)) = ((N : ℝ) ^ 2) ^ 2 by push_cast; ring]
    exact Real.sqrt_sq (by positivity)
  have hlog : Real.log (((N ^ 4 : ℕ) : ℝ)) ≤ 4 * N := by
    push_cast
    rw [Real.log_pow]
    have := Real.log_le_sub_one_of_pos (by linarith : (0 : ℝ) < N)
    push_cast
    linarith
  have hlog0 : 0 ≤ Real.log (((N ^ 4 : ℕ) : ℝ)) := Real.log_nonneg (by
    exact_mod_cast (by omega : 1 ≤ N ^ 4))
  rw [hsqrt] at h1
  have h3 : C * (1 + Real.log (((N ^ 4 : ℕ) : ℝ))) ≤ |C| * (5 * N) := by
    calc C * (1 + Real.log (((N ^ 4 : ℕ) : ℝ)))
        ≤ |C| * (1 + Real.log (((N ^ 4 : ℕ) : ℝ))) :=
          mul_le_mul_of_nonneg_right (le_abs_self C) (by linarith)
      _ ≤ |C| * (5 * N) := mul_le_mul_of_nonneg_left (by linarith) (abs_nonneg C)
  have hceil : 10 * |C| / Δ + 1 ≤ N := by
    have := Nat.le_ceil (10 * |C| / Δ)
    rw [hN]
    push_cast
    linarith
  have hNC : 10 * |C| < Δ * N := by
    rw [div_add_one hΔ.ne', div_le_iff₀ hΔ] at hceil
    linarith
  nlinarith [abs_nonneg C]

/-- **Fast logarithmic schedules: linear regret.** For $\eta_t = c \log t$ with $c > 2$, there is
a constant $a > 0$ such that the regret on the bandit with the reward $1/2$ and a Bernoulli reward
of mean $3/4$ is at least $a (n - 1)$ for every $n$. -/
theorem fast_log_schedule {c : ℝ} (hc : 2 < c) :
    ∃ a : ℝ, 0 < a ∧ ∀ n : ℕ,
      a * ((n : ℝ) - 1) ≤ regret bernoulliBandit (boltzmann fun t => c * Real.log t) n := by
  have hs : Summable fun t : ℕ => Real.exp (-(c * Real.log t) / 2) := by
    refine (summable_nat_add_iff 1).1 ?_
    have hp : Summable fun t : ℕ => ((t : ℝ)) ^ (-c / 2) :=
      Real.summable_nat_rpow.2 (by linarith)
    refine ((summable_nat_add_iff 1).2 hp).congr fun t => ?_
    rw [Real.rpow_def_of_pos (by positivity)]
    congr 1
    push_cast
    ring
  refine ⟨Real.exp (-∑' t : ℕ, Real.exp (-(c * Real.log t) / 2)) / 16, by positivity,
    fun n => ?_⟩
  have := (boltzmann_regret_fast (ν := bernoulliBandit) rfl rfl _).2 hs n
  calc _ = ((n : ℝ) - 1) / 16 * Real.exp (-∑' t : ℕ, Real.exp (-(c * Real.log t) / 2)) := by
        ring
    _ ≤ _ := this

end CSLibExtTest.MachineLearning.Bandit.BoltzmannExploration
