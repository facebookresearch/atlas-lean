/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.MachineLearning.Bandit.KeepUntilFailures
import Mathlib.Probability.Distributions.Bernoulli
import Mathlib.Probability.ProductMeasure
import Mathlib.Algebra.BigOperators.Fin

/-!
# Tests for keeping an arm until it fails m times in a row

* Independent rewards: on the sequences of rewards with the product of Bernoulli laws with success
  probability $p$, the first $t$ rewards have the law of the theorems, so for $p < 1$ a stay has the
  mean length $\sum_{j=1}^{m} (1 - p)^{-j}$ and brings $(1 - p)^{-m} - 1$ successes on average.
* Two arms with the success probabilities $3/5$ and $1/2$: for $m = 1$ the shares $5/9$ and $4/9$
  and the success rate $5/9$; for $m = 2$ the mean stays $35/4$ and $6$ and the success rate
  $33/59 > 5/9$.
* An arm that fails at every pull is left after exactly $m$ pulls, with no success.
* For $m \ge 1$ an arm that succeeds at every pull is never left, so the success probability must be
  below $1$.
* With one arm and $p < 1$ the expression $R_m$ is $p$ for every $m \ge 1$.
-/

open MeasureTheory ProbabilityTheory Finset Filter unitInterval
open Cslib.MachineLearning.Bandit.KeepUntilFailures
open scoped ENNReal

namespace CSLibExtTest.MachineLearning.Bandit.KeepUntilFailures

/-! ### Independent rewards on the sequence space -/

/-- The law of independent rewards with success probability $p$ on the sequences of rewards. -/
noncomputable abbrev rewardLaw (p : I) : Measure (ℕ → Bool) :=
  Measure.infinitePi fun _ => bernoulliMeasure true false p

/-- **On the sequences of rewards with independent rewards of success probability $p$, the
first $t$ rewards take given values $g_0, \dots, g_{t-1}$ with probability $\prod_{s<t} c_s$, where
$c_s = p$ if $g_s = 1$ and $c_s = 1 - p$ if $g_s = 0$.** -/
theorem reward_law (p : I) (t : ℕ) (g : Fin t → Bool) :
    (rewardLaw p).real {ω | ∀ s : Fin t, ω s = g s} =
      ∏ s, if g s then (p : ℝ) else 1 - p := by
  classical
  set T : ℕ → Set Bool := fun i => if h : i < t then {g ⟨i, h⟩} else Set.univ with hT
  have hset : {ω : ℕ → Bool | ∀ s : Fin t, ω s = g s} = Set.pi (↑(range t)) T := by
    ext ω
    simp only [Set.mem_ofPred_eq, Set.mem_pi, coe_range, Set.mem_Iio, hT]
    constructor
    · intro h i hi
      simp only [hi, ↓reduceDIte, Set.mem_singleton_iff]
      exact h ⟨i, hi⟩
    · intro h s
      have := h s s.2
      simpa using this
  unfold rewardLaw
  rw [hset, measureReal_def, Measure.infinitePi_pi (fun _ => bernoulliMeasure true false p)
      (s := range t) (t := T) fun i _ => by simp only [hT]; split_ifs <;> measurability,
    ENNReal.toReal_prod, ← Fin.prod_univ_eq_prod_range (fun i => (bernoulliMeasure true false p
      (T i)).toReal) t]
  refine prod_congr rfl fun s _ => ?_
  simp only [hT, s.2, ↓reduceDIte, Fin.eta]
  rw [← measureReal_def]
  cases g s
  · exact bernoulliMeasure_real_apply_of_notMem_of_mem p (measurableSet_singleton _) (by simp)
      (by simp)
  · exact bernoulliMeasure_real_apply_of_mem_of_notMem p (measurableSet_singleton _) (by simp)
      (by simp)

/-- **On the sequences of rewards with independent rewards of success probability $p < 1$, the
stay until $m$ failures in a row has the mean length $\sum_{j=1}^{m} (1 - p)^{-j}$ and brings
$(1 - p)^{-m} - 1$ successes on average.** -/
theorem coin_stay (p : I) (hp : (p : ℝ) < 1) (m : ℕ) :
    ∫⁻ ω, stayLength m ω ∂rewardLaw p = ENNReal.ofReal (stayMean m p) ∧
      ∫⁻ ω, staySuccesses m ω ∂rewardLaw p = ENNReal.ofReal ((1 - (p : ℝ))⁻¹ ^ m - 1) := by
  have h := stay_length_mean (P := rewardLaw p) (X := fun t ω => ω t)
    (fun t => measurable_pi_apply t) hp (reward_law p) m
  exact ⟨h.1, h.2.2.1⟩

/-! ### Two arms with success probabilities `3/5` and `1/2` -/

/-- The success probabilities $3/5$ and $1/2$. -/
noncomputable def twoArms : Fin 2 → ℝ := ![3 / 5, 1 / 2]

/-- **For the success probabilities $3/5$ and $1/2$ and stays that end at the first failure, the
stays have the shares $5/9$ and $4/9$ of the mean length of a cycle, and the success rate of a cycle
is $5/9$.** -/
theorem two_arms_one_failure :
    stayMean 1 (twoArms 0) / ∑ j, stayMean 1 (twoArms j) = 5 / 9 ∧
      stayMean 1 (twoArms 1) / ∑ j, stayMean 1 (twoArms j) = 4 / 9 ∧
      cycleRate twoArms 1 = 5 / 9 := by
  simp only [stayMean, cycleRate, twoArms, Fin.sum_univ_two, Matrix.cons_val_zero,
    Matrix.cons_val_one, sum_range_one, pow_one]
  norm_num

/-- **For the success probabilities $3/5$ and $1/2$ and stays until two failures in a row, the
stays have the mean lengths $35/4$ and $6$, and the success rate of a cycle is $33/59$, above the
rate $5/9$ for stays that end at the first failure.** -/
theorem two_arms_two_failures :
    stayMean 2 (twoArms 0) = 35 / 4 ∧ stayMean 2 (twoArms 1) = 6 ∧
      cycleRate twoArms 2 = 33 / 59 ∧ cycleRate twoArms 1 < cycleRate twoArms 2 := by
  have h1 := two_arms_one_failure.2.2
  have h2 : cycleRate twoArms 2 = 33 / 59 := by
    simp only [stayMean, cycleRate, twoArms, Fin.sum_univ_two, Matrix.cons_val_zero,
      Matrix.cons_val_one, sum_range_succ, sum_range_zero]
    norm_num
  refine ⟨?_, ?_, h2, by rw [h1, h2]; norm_num⟩ <;>
    simp only [stayMean, twoArms, Matrix.cons_val_zero, Matrix.cons_val_one, sum_range_succ,
      sum_range_zero] <;> norm_num

/-! ### Degenerate cases -/

/-- **An arm that fails at every pull is left after exactly $m$ pulls, with no success, and the mean
length of a stay for the success probability $0$ is $m$.** -/
theorem failing_arm (m : ℕ) :
    stayLength m (fun _ => false) = m ∧ staySuccesses m (fun _ => false) = 0 ∧
      stayMean m 0 = m := by
  have hrun : ∀ s, failureRun (fun _ => false) s = s := by
    intro s
    induction s with
    | zero => rfl
    | succ s ih => simp [failureRun, ih]
  have hiff : ∀ t, (∀ s ≤ t, failureRun (fun _ => false) s < m) ↔ t < m := by
    intro t
    simp only [hrun]
    exact ⟨fun h => h t le_rfl, fun h s hs => lt_of_le_of_lt hs h⟩
  refine ⟨?_, by simp [staySuccesses], by simp [stayMean]⟩
  simp only [stayLength, hiff]
  rw [tsum_eq_sum (s := range m) fun t ht => by simp [mem_range.not.1 ht],
    sum_congr rfl fun t ht => (by simp [mem_range.1 ht] : (if t < m then (1 : ℝ≥0∞) else 0) = 1)]
  simp

/-- **For $m \ge 1$, an arm that succeeds at every pull is never left, so the success
probability must be below $1$.** -/
theorem succeeding_arm {m : ℕ} (hm : 1 ≤ m) : stayLength m (fun _ => true) = ∞ := by
  have hrun : ∀ s, failureRun (fun _ => true) s = 0 := by
    intro s
    cases s <;> rfl
  simp only [stayLength, hrun, show (0 : ℕ) < m by omega, implies_true, ↓reduceIte]
  exact ENNReal.tsum_const_eq_top_of_ne_zero one_ne_zero

/-- **With one arm of success probability $p < 1$, the success rate of a cycle is $p$, for every
$m \ge 1$.** -/
theorem one_arm (p : I) (hp : (p : ℝ) < 1) {m : ℕ} (hm : 1 ≤ m) :
    cycleRate (fun _ : Unit => (p : ℝ)) m = p := by
  have hpos : 0 < stayMean m p := by
    unfold stayMean
    exact sum_pos (fun j _ => pow_pos (inv_pos.2 (by linarith)) _)
      (nonempty_range_iff.2 (by omega))
  have hmul := (stay_length_mean (P := rewardLaw p) (X := fun t ω => ω t)
    (fun t => measurable_pi_apply t) hp (reward_law p) m).2.2.2.1
  simp only [cycleRate, Fintype.univ_unit, sum_singleton, ← hmul]
  field_simp

end CSLibExtTest.MachineLearning.Bandit.KeepUntilFailures
