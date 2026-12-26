/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.MachineLearning.Bandit.SmallBonus
public import CSLibExt.MachineLearning.UCB1.Basic
import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Probability.Distributions.Bernoulli
import Mathlib.Probability.Independence.InfinitePi
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

/-!
# Tests for an exploration bonus that is too small

* At `a = 2` a run of the index rule is a run of UCB1.
* Runs for `a > 0` are the runs of UCB1 on the rewards multiplied by `√(2/a)`; the tests take them
  from UCB1 with ties broken toward the least index.
* With `a = 1/5`, `c = 1/2`, `n = 100` and `m = 4` (`a log 100 ≤ c² · 4` since
  `log 100 ≤ 5`): if the first four rewards of the second arm are `0`, it is played at most four
  times in the first hundred rounds. The greedy rule `a = 0` with `m = 1`.
* The second arm pays `1` with probability `3/5` and `0` otherwise, independently, on the infinite
  product of these laws: with probability at least `(2/5)^4`, the second arm is played at most four
  times in the first hundred rounds, and the arm paying `1/2` at least `96 · (2/5)^4` times on
  average. Every hypothesis is proved.
* On the same problem `a log(5/2) < c²`, so the expected number of plays of the arm paying `1/2`
  grows faster than any multiple of `log n`, and eventually exceeds `(1/5) n^{1 - β}`.
-/

open Real Finset MeasureTheory ProbabilityTheory Filter unitInterval
open scoped ENNReal
open Cslib.MachineLearning.UCB1 Cslib.MachineLearning.Bandit.SmallBonus

namespace CSLibExtTest.MachineLearning.Bandit.SmallBonus

-- At `a = 2` the index rule is UCB1.
example {K : ℕ} (x : Fin K → ℕ → ℝ) (A : ℕ → Fin K) : IsBonusRun 2 x A ↔ IsUCB1Run x A :=
  Iff.rfl

-- For `a > 0`, a run of UCB1 on the rewards multiplied by `√(2/a)` is a run of the index rule with
-- bonus constant `a`.
private theorem isBonusRun_of_isUCB1Run {K : ℕ} {a : ℝ} (ha : 0 < a) {x : Fin K → ℕ → ℝ}
    {A : ℕ → Fin K} (h : IsUCB1Run (fun j k ↦ √(2 / a) * x j k) A) : IsBonusRun a x A := by
  obtain ⟨h1, h2⟩ := h
  refine ⟨h1, fun t ht j ↦ ?_⟩
  have hsc : 0 < √(2 / a) := sqrt_pos.2 (by positivity)
  -- The UCB1 index of the scaled rewards is `√(2/a)` times the index with constant `a`.
  have hscale : ∀ (c : Fin K → ℕ) (i : Fin K),
      ucb1Index (fun j k ↦ √(2 / a) * x j k) t c i =
        √(2 / a) * ((∑ m ∈ range (c i), x i m) / c i + √(a * log t / c i)) := by
    intro c i
    simp only [ucb1Index]
    rw [← mul_sum, mul_add, mul_div_assoc, ← sqrt_mul (by positivity)]
    congr 2
    field_simp
  have := h2 t ht j
  rw [hscale, hscale] at this
  exact le_of_mul_le_mul_left this hsc

/-! ### One path -/

-- The constant `√10 = √(2 / (1/5))`.
private theorem two_div_fifth : (2 : ℝ) / (1 / 5) = 10 := by norm_num

-- `log 100 ≤ 5`, since `100 ≤ e^5`.
private theorem log_hundred_le : log 100 ≤ 5 := by
  rw [log_le_iff_le_exp (by norm_num)]
  have he : (2.7 : ℝ) ≤ exp 1 := by linarith [exp_one_gt_d9]
  have h5 : exp 5 = exp 1 ^ 5 := by rw [← exp_nat_mul]; norm_num
  rw [h5]
  calc (100 : ℝ) ≤ 2.7 ^ 5 := by norm_num
    _ ≤ exp 1 ^ 5 := by gcongr

-- The stacks of the path where every reward of the second arm is `0`.
private noncomputable def zeroStacks : Fin 2 → ℕ → ℝ := fun j _ ↦ if j = 0 then 1 / 2 else 0

-- With `a = 1/5`, `c = 1/2`, `n = 100` and `m = 4`: the second arm is played at most four times,
-- the first at least `96` times.
example :
    Nat.count (ucb1Arm (fun j k ↦ √10 * zeroStacks j k) · = 1) 100 ≤ 4 ∧
      96 ≤ Nat.count (ucb1Arm (fun j k ↦ √10 * zeroStacks j k) · = 0) 100 := by
  have hrun : IsBonusRun (1 / 5) zeroStacks (ucb1Arm (fun j k ↦ √10 * zeroStacks j k)) := by
    refine isBonusRun_of_isUCB1Run (by norm_num) ?_
    rw [two_div_fifth]
    exact isUCB1Run_ucb1Arm _
  have h := count_le_of_zeros (n := 100) (m := 4) (by norm_num : (0 : ℝ) < 1 / 2)
    (fun k ↦ by simp [zeroStacks]) hrun (by norm_num)
    (by push_cast; nlinarith [log_hundred_le, log_nonneg (by norm_num : (1 : ℝ) ≤ 100)])
    (fun k _ ↦ by simp [zeroStacks])
  exact h

-- The greedy rule `a = 0`: after one reward `0`, the second arm is never played again.
example (A : ℕ → Fin 2) (hA : IsBonusRun 0 zeroStacks A) (n : ℕ) :
    Nat.count (A · = 1) n ≤ 1 := by
  refine (count_le_of_zeros (m := 1) (by norm_num : (0 : ℝ) < 1 / 2)
    (fun k ↦ by simp [zeroStacks]) hA le_rfl (by simp) (fun k _ ↦ by simp [zeroStacks])).1

/-! ### Random rewards -/

-- The probability `3/5`.
private noncomputable def q : I := ⟨3 / 5, by norm_num, by norm_num⟩

-- Independent rewards of the second arm: `1` with probability `3/5` and `0` otherwise.
private noncomputable abbrev P : Measure (ℕ → ℝ) := Measure.infinitePi fun _ ↦
  bernoulliMeasure (1 : ℝ) 0 q

-- The stacks: the first arm always pays `1/2`, the second pays the coordinates.
private noncomputable def X : Fin 2 → ℕ → (ℕ → ℝ) → ℝ := fun j k ω ↦
  if j = 0 then 1 / 2 else ω k

private theorem X_zero (k : ℕ) (ω : ℕ → ℝ) : X 0 k ω = 1 / 2 := by simp [X]

private theorem X_one (k : ℕ) : X 1 k = fun ω ↦ ω k := by
  funext ω
  simp [X]

private theorem measurable_X (k : ℕ) : Measurable (X 1 k) := by
  rw [X_one]
  exact measurable_pi_apply k

private theorem indep_X : iIndepFun (X 1) P := by
  have h := iIndepFun_infinitePi (P := fun _ : ℕ ↦ bernoulliMeasure (1 : ℝ) 0 q)
    (X := fun _ ↦ id) fun _ ↦ measurable_id
  have : X 1 = fun k ω ↦ id (ω k) := by
    funext k ω
    simp [X]
  rw [this]
  exact h

private theorem zero_X (k : ℕ) : 1 - 3 / 5 ≤ P.real {ω | X 1 k ω = 0} := by
  have hmp := measurePreserving_eval_infinitePi (fun _ : ℕ ↦ bernoulliMeasure (1 : ℝ) 0 q) k
  have hset : {ω | X 1 k ω = 0} = (fun ω : ℕ → ℝ ↦ ω k) ⁻¹' {0} := by
    ext ω
    simp [X]
  rw [hset, measureReal_def, ← Measure.map_apply (measurable_pi_apply k)
    (measurableSet_singleton 0), hmp.map_eq, ← measureReal_def,
    bernoulliMeasure_real_apply_of_notMem_of_mem q (measurableSet_singleton 0) (by norm_num)
      (by simp)]
  simp [q]

-- The runs: UCB1 with ties broken toward the least index, on the rewards multiplied by `√10`.
private noncomputable def run (ω : ℕ → ℝ) : ℕ → Fin 2 := ucb1Arm fun j k ↦ √10 * X j k ω

private theorem isBonusRun_run (ω : ℕ → ℝ) :
    IsBonusRun (1 / 5) (fun j k ↦ X j k ω) (run ω) := by
  refine isBonusRun_of_isUCB1Run (by norm_num) ?_
  rw [two_div_fifth]
  exact isUCB1Run_ucb1Arm _

-- With probability at least `(2/5)^4` the second arm is played at most four times in the first
-- hundred rounds, and the arm paying `1/2` is played at least `96 · (2/5)^4` times on average.
example :
    (2 / 5 : ℝ) ^ 4 ≤ P.real {ω | Nat.count (run ω · = 1) 100 ≤ 4} ∧
      ENNReal.ofReal (96 * (2 / 5) ^ 4) ≤ ∫⁻ ω, (Nat.count (run ω · = 0) 100 : ℝ≥0∞) ∂P := by
  have h := lintegral_count_ge (n := 100) (m := 4) (by norm_num : (0 : ℝ) < 1 / 2)
    (by norm_num : (3 / 5 : ℝ) ≤ 1) X_zero measurable_X indep_X zero_X isBonusRun_run
    (by norm_num)
    (by push_cast; nlinarith [log_hundred_le, log_nonneg (by norm_num : (1 : ℝ) ≤ 100)])
  norm_num at h ⊢
  exact h

-- `a log(5/2) < c²`: since `5/2 < e`, `log(5/2) < 1`.
private theorem small_constant : 1 / 5 * log (1 / (1 - 3 / 5)) < (1 / 2 : ℝ) ^ 2 := by
  have h : log (1 / (1 - 3 / 5) : ℝ) < 1 := by
    rw [log_lt_iff_lt_exp (by norm_num)]
    linarith [exp_one_gt_d9]
  linarith

-- The expected number of plays of the arm paying `1/2` grows faster than any multiple of `log n`,
-- and eventually exceeds `(1/5) n^{1 - β}`.
example :
    Tendsto (fun n : ℕ ↦ (∫⁻ ω, (Nat.count (run ω · = 0) n : ℝ≥0∞) ∂P).toReal / log n)
      atTop atTop ∧
    ∀ᶠ n : ℕ in atTop, ENNReal.ofReal ((1 - 3 / 5) / 2 * (n : ℝ) ^
      (1 - 1 / 5 * log (1 / (1 - 3 / 5)) / (1 / 2) ^ 2)) ≤
        ∫⁻ ω, (Nat.count (run ω · = 0) n : ℝ≥0∞) ∂P := by
  have h := lintegral_count_ge_rpow (by norm_num : (0 : ℝ) < 1 / 2)
    (by norm_num : (3 / 5 : ℝ) ≤ 1) X_zero measurable_X indep_X zero_X isBonusRun_run
  simp only at h
  exact ⟨h.2.2 (by norm_num) small_constant, h.2.1 (by norm_num)⟩

end CSLibExtTest.MachineLearning.Bandit.SmallBonus
