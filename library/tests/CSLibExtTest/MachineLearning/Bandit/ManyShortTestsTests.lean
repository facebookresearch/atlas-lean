/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import CSLibExt.MachineLearning.Bandit.ManyShortTests
import Mathlib.Probability.Independence.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

open MeasureTheory ProbabilityTheory Filter Topology Set
open scoped NNReal
open Cslib.MachineLearning.Bandit.ManyShortTests

namespace CSLibExtTest.MachineLearning.Bandit.ManyShortTests

/-! ## One test on a product of two Gaussian laws -/

-- The two coordinates of a product of Gaussian laws have these laws.
theorem map_fst_gaussian (v w : ℝ≥0) :
    ((gaussianReal 0 v).prod (gaussianReal 0 w)).map Prod.fst = gaussianReal 0 v := by
  rw [Measure.map_fst_prod, measure_univ, one_smul]

theorem map_snd_gaussian (v w : ℝ≥0) :
    ((gaussianReal 0 v).prod (gaussianReal 0 w)).map Prod.snd = gaussianReal 0 w := by
  rw [Measure.map_snd_prod, measure_univ, one_smul]

-- The effect and the noise as the two coordinates of a product of Gaussian laws.
theorem gain_prod (v w : ℝ≥0) :
    ∫ p : ℝ × ℝ, (if 0 < p.1 + p.2 then p.1 else 0) ∂(gaussianReal 0 v).prod (gaussianReal 0 w) =
      v / √(2 * Real.pi * (v + w)) := by
  have h := integral_gain_of_tests (P := (gaussianReal 0 v).prod (gaussianReal 0 w)) (m := 1)
    (D := fun _ ↦ Prod.fst) (Z := fun _ ↦ Prod.snd) (fun _ ↦ measurable_fst)
    (fun _ ↦ measurable_snd)
    (fun _ ↦ indepFun_prod (X := id) (Y := id) measurable_id measurable_id)
    (fun _ ↦ map_fst_gaussian v w) (fun _ ↦ map_snd_gaussian v w)
  simpa using h

-- Effect and noise of variance `1`: the mean gain is `1 / √(4π)`.
example : ∫ p : ℝ × ℝ, (if 0 < p.1 + p.2 then p.1 else 0)
    ∂(gaussianReal 0 1).prod (gaussianReal 0 1) = 1 / √(4 * Real.pi) := by
  rw [gain_prod]
  push_cast
  rw [show (2 : ℝ) * Real.pi * (1 + 1) = 4 * Real.pi by ring]

-- No effect (`σ = 0`): the mean gain is `0`, whatever the noise.
example (w : ℝ≥0) : ∫ p : ℝ × ℝ, (if 0 < p.1 + p.2 then p.1 else 0)
    ∂(gaussianReal 0 0).prod (gaussianReal 0 w) = 0 := by
  rw [gain_prod]
  simp

-- A perfect test (`w = 0`): the mean gain is the mean of `max(Δ, 0)`, that is `√v / √(2π)`.
example (v : ℝ≥0) : ∫ p : ℝ × ℝ, (if 0 < p.1 + p.2 then p.1 else 0)
    ∂(gaussianReal 0 v).prod (gaussianReal 0 0) = √v / √(2 * Real.pi) := by
  rw [gain_prod, NNReal.coe_zero, add_zero]
  rcases eq_or_lt_of_le v.coe_nonneg with h | h
  · rw [← h]
    simp
  · rw [mul_comm (2 * Real.pi), Real.sqrt_mul h.le]
    have hs : 0 < √(v : ℝ) := Real.sqrt_pos.mpr h
    have hsq : √(v : ℝ) ^ 2 = v := Real.sq_sqrt h.le
    have hp : 0 < √(2 * Real.pi) := by positivity
    field_simp
    rw [hsq]

-- Three ideas on the same product: the mean total gain is three times the gain of one.
example (v w : ℝ≥0) : ∫ p : ℝ × ℝ, ∑ _i : Fin 3, (if 0 < p.1 + p.2 then p.1 else 0)
    ∂(gaussianReal 0 v).prod (gaussianReal 0 w) = 3 * (v / √(2 * Real.pi * (v + w))) := by
  have h := integral_gain_of_tests (P := (gaussianReal 0 v).prod (gaussianReal 0 w)) (m := 3)
    (D := fun _ ↦ Prod.fst) (Z := fun _ ↦ Prod.snd) (fun _ ↦ measurable_fst)
    (fun _ ↦ measurable_snd)
    (fun _ ↦ indepFun_prod (X := id) (Y := id) measurable_id measurable_id)
    (fun _ ↦ map_fst_gaussian v w) (fun _ ↦ map_snd_gaussian v w)
  push_cast at h
  exact h

/-! ## The total gain -/

-- No effect: the total gain is `0`.
example (s N m : ℝ) : totalGain 0 s N m = 0 := by
  simp [totalGain]

-- One idea, tested on all the users.
example (σ s N : ℝ) : totalGain σ s N 1 = σ ^ 2 / √(2 * Real.pi * (σ ^ 2 + s ^ 2 / N)) := by
  simp [totalGain]

-- `σ = 1`, `s² = 50` (so `r = 50`), `N = 1000`: sixty ideas give `30 / √(2π)`.
theorem totalGain_sixty : totalGain 1 √50 1000 60 = 30 / √(2 * Real.pi) := by
  rw [totalGain, Real.sq_sqrt (by norm_num)]
  rw [show (2 : ℝ) * Real.pi * (1 ^ 2 + 50 * 60 / 1000) = 2 ^ 2 * (2 * Real.pi) by ring,
    Real.sqrt_mul (by norm_num), Real.sqrt_sq (by norm_num)]
  have hp : 0 < √(2 * Real.pi) := by positivity
  field_simp
  norm_num

-- The same gain in the form `c m / √(1 + r m / N)` with `c = 1 / √(2π)` and `r = 50`.
example (m : ℝ) : totalGain 1 √50 1000 m = 1 / √(2 * Real.pi) * m / √(1 + 50 * m / 1000) := by
  rw [(totalGain_spec (by norm_num : (0 : ℝ) < 1000)).1 one_pos, Real.sq_sqrt (by norm_num)]
  norm_num

-- The upper bound at sixty ideas: `30 / √(2π) ≤ √(60000 / (100π)) = √1200 / √(2π)`.
example : totalGain 1 √50 1000 60 ≤ 1 ^ 2 * √(60 * 1000 / (2 * Real.pi * √50 ^ 2)) :=
  (totalGain_spec (by norm_num : (0 : ℝ) < 1000)).2.2.2.1 (by positivity) 60 (by norm_num)

-- Twice as many ideas gain at least `√2` times more: from twenty to forty ideas.
example : √2 * totalGain 1 √50 1000 20 ≤ totalGain 1 √50 1000 (2 * 20) :=
  (totalGain_spec (by norm_num : (0 : ℝ) < 1000)).2.1 20 (by norm_num)

-- Sixty ideas gain more than twenty.
example : totalGain 1 √50 1000 20 < totalGain 1 √50 1000 60 :=
  (totalGain_spec (by norm_num : (0 : ℝ) < 1000)).2.2.1 one_ne_zero
    (by norm_num : (20 : ℝ) ∈ Ici 0) (by norm_num : (60 : ℝ) ∈ Ici 0) (by norm_num)

-- A negative `σ` gives the same gain as `|σ|`, and the gain still increases.
example : StrictMonoOn (totalGain (-1) √50 1000) (Ici 0) :=
  (totalGain_spec (by norm_num : (0 : ℝ) < 1000)).2.2.1 (by norm_num)

-- The gain per square root of the number of ideas tends to `√(1000 / (100π)) = √(10/π)`.
example : Tendsto (fun m ↦ totalGain 1 √50 1000 m / √m) atTop
    (𝓝 (√(10 / Real.pi))) := by
  have h := (totalGain_spec (σ := 1) (s := √50) (by norm_num : (0 : ℝ) < 1000)).2.2.2.2
    (by positivity)
  rw [Real.sq_sqrt (by norm_num), show (1000 : ℝ) / (2 * Real.pi * 50) = 10 / Real.pi by
    field_simp; norm_num, one_pow, one_mul] at h
  exact h

/-! ## A price per idea -/

-- A price at least `c`: testing no idea is best.
example (r N m : ℝ) (hr : 0 < r) (hN : 0 < N) (hm : 0 ≤ m) :
    (∀ m', 0 ≤ m' → netGain 1 1 r N m' ≤ netGain 1 1 r N m) ↔ m = 0 :=
  (netGain_max_iff one_pos).1 le_rfl r N hr hN m hm

-- `c = 16`, `k = 5`: the best `t` is `3`.
theorem best_t_eq_three {t : ℝ} (ht : 0 < t)
    (heq : (16 : ℝ) * (2 + t) = 2 * 5 * (1 + t) * √(1 + t)) : t = 3 := by
  set u := √(1 + t) with hu
  have hu0 : 0 < u := Real.sqrt_pos.mpr (by linarith)
  have hsq : u ^ 2 = 1 + t := Real.sq_sqrt (by linarith)
  have hcubic : (u - 2) * (10 * u ^ 2 + 4 * u + 8) = 0 := by nlinarith
  have hu2 : u = 2 := by
    have := (mul_eq_zero.mp hcubic).resolve_right (by positivity)
    linarith
  nlinarith

-- With `r = 50` and `N = 1000` the net gain is largest at sixty ideas, about seventeen users each;
-- with `N = 2000`, at a hundred and twenty ideas, again `50 / 3` users each.
example : (∀ m', 0 ≤ m' → netGain 16 5 50 1000 m' ≤ netGain 16 5 50 1000 60) ∧
    (∀ m', 0 ≤ m' → netGain 16 5 50 2000 m' ≤ netGain 16 5 50 2000 120) := by
  obtain ⟨t, ht, heq, hmax⟩ := (netGain_max_iff (c := 16) (by norm_num : (0 : ℝ) < 5)).2
    (by norm_num)
  have h3 := best_t_eq_three ht heq
  subst h3
  exact ⟨(hmax 50 1000 (by norm_num) (by norm_num) 60 (by norm_num)).mpr (by norm_num),
    (hmax 50 2000 (by norm_num) (by norm_num) 120 (by norm_num)).mpr (by norm_num)⟩

-- The net gain at sixty ideas is `180`.
example : netGain 16 5 50 1000 60 = 180 := by
  rw [netGain, show (1 : ℝ) + 50 * 60 / 1000 = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  norm_num

end CSLibExtTest.MachineLearning.Bandit.ManyShortTests
