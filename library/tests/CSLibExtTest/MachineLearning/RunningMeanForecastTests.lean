/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.MachineLearning.RunningMeanForecast
public import MathlibExt.Analysis.Convex.OnlineGradientDescentStronglyConvex
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.IntervalCases
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.MeasureTheory.Measure.Count

/-!
# Tests for the running mean as a forecaster

* With one day the regret is $(x_0 - c)^2$; with constant numbers $b$ over $n \ge 1$ days it is
  $(b - c)^2$.
* The numbers $0, 1, 0, 1$ with the first prediction $1/2$ have regret $17/18$.
* With one day and one ball of each colour every forecaster has regret at least $1/4$ on some
  number $0$ or $1$; with two days its mean regret over the urn is at least $11/36$, with equality
  for the forecast $(1 + k_t)/(2 + t)$.
* For $c = 1/5$ and $C = 100$ some number $n$ of days makes every forecaster pay more than
  $\frac{1}{5} \log n + 100$ on some sequence of numbers $0$ or $1$.
* The bound $1 + \log n$ for numbers in $[0, 1]$, from online gradient descent for strongly
  convex losses.
* Two fair coins and the first prediction $1/2$: the mean regret over two days is $1/2$, from the
  formula for uncorrelated numbers and by enumeration of all $4$ sequences.
-/

@[expose] public section

namespace CSLibExtTest.MachineLearning.RunningMeanForecast

open Finset MeasureTheory ProbabilityTheory Cslib.MachineLearning.RunningMeanForecast

/-- With one day, the regret is the squared error of the first prediction. -/
example (c : ℝ) (x : ℕ → ℝ) : regret (runningMean c x) x 1 = (x 0 - c) ^ 2 := by
  rw [regret_runningMean c x le_rfl]
  simp

/-- With constant numbers `b`, the running mean is right from the second day on, and the regret is
`(b - c) ^ 2` for every number of days `n ≥ 1`. -/
example (b c : ℝ) {n : ℕ} (hn : 1 ≤ n) :
    regret (runningMean c fun _ => b) (fun _ => b) n = (b - c) ^ 2 := by
  rw [regret_runningMean c _ hn]
  have h : ∀ t ∈ Ico 1 n, (b - runningMean c (fun _ => b) t) ^ 2 / ((t : ℝ) + 1) = 0 :=
    fun t ht => by
      have ht0 : t ≠ 0 := by simp at ht; omega
      have htpos : (t : ℝ) ≠ 0 := by exact_mod_cast ht0
      simp only [runningMean, ht0, ↓reduceIte, sum_const, card_range, nsmul_eq_mul]
      field_simp
      ring
  rw [sum_eq_zero h, add_zero]

/-- The numbers `0, 1, 0, 1` with the first prediction `1/2`: the regret is
`1/4 + 1/2 + 1/12 + 1/9 = 17/18`. -/
example : regret (runningMean (1 / 2) fun t => ((t % 2 : ℕ) : ℝ)) (fun t => ((t % 2 : ℕ) : ℝ)) 4 =
    17 / 18 := by
  rw [regret_runningMean _ _ (by norm_num)]
  simp [runningMean, sum_range_succ, Finset.sum_Ico_succ_top]
  norm_num

/-- With one day and one ball of each colour, the lower bound is `1/4`: every forecaster has, on
some `0/1` number, regret at least `1/4`. -/
example (F : (t : ℕ) → (Fin t → ℝ) → ℝ) :
    ∃ x : ℕ → ℝ, (∀ t, x t = 0 ∨ x t = 1) ∧ 1 / 4 ≤ regret (forecast F x) x 1 := by
  obtain ⟨x, hx, h⟩ := exists_regret_ge.1 F 1 le_rfl 1 le_rfl
  refine ⟨x, hx, le_trans (le_of_eq ?_) h⟩
  norm_num

/-- With two days and one ball of each colour, the mean regret of every forecaster under the urn
is at least `(1/6) (1 + 1/2 + 1/3) = 11/36`, with equality for the forecaster
`(1 + number of ones) / (2 + t)`. -/
example (F : (t : ℕ) → (Fin t → ℝ) → ℝ) :
    11 / 36 ≤ ∑ y, urnWeight 1 2 y * regret (forecast F (boolSeq y)) (boolSeq y) 2 ∧
    ∑ y, urnWeight 1 2 y * regret (forecast (urnForecast 1) (boolSeq y)) (boolSeq y) 2 =
      11 / 36 := by
  obtain ⟨-, -, h1, h2⟩ := urn_mean_regret F (a := 1) le_rfl (n := 2) (by norm_num)
  have e : ((1 : ℕ) : ℝ) / (2 * (2 * ((1 : ℕ) : ℝ) + 1)) *
      (1 + ∑ t ∈ range 2, 1 / ((t : ℝ) + 2 * ((1 : ℕ) : ℝ))) = 11 / 36 := by
    simp [sum_range_succ]
    norm_num
  rw [e] at h1 h2
  exact ⟨h1, h2⟩

/-- No constant below `1/4`: for `c = 1/5` and `C = 100` some number of days `n` makes every
forecaster pay more than `log n / 5 + 100` on some `0/1` sequence. -/
example : ∃ n : ℕ, 1 ≤ n ∧ ∀ F : (t : ℕ) → (Fin t → ℝ) → ℝ, ∃ x : ℕ → ℝ,
    (∀ t, x t = 0 ∨ x t = 1) ∧ 1 / 5 * Real.log n + 100 < regret (forecast F x) x n :=
  exists_regret_ge.2 (1 / 5) (by norm_num) 100

/-- The bound `1 + log n` from online gradient descent for strongly convex losses: the
losses `a ↦ (x_t - a)²` are `2`-strongly convex with derivative `2 (a - x_t)` at most `2` in
absolute value on `[0, 1]`, and gradient descent from `1/2` with the steps `1 / (2 (t + 1))` is the
running mean. -/
example {x : ℕ → ℝ} {n : ℕ} (hn : 1 ≤ n) (hx : ∀ t, x t ∈ Set.Icc 0 1) :
    regret (runningMean (1 / 2) x) x n ≤ 1 + Real.log n := by
  set m := (∑ s ∈ range n, x s) / n
  have hmem : ∀ t, runningMean (1 / 2) x t ∈ Set.Icc (0 : ℝ) 1 := fun t => by
    rcases Nat.eq_zero_or_pos t with rfl | ht
    · norm_num [runningMean]
    have htpos : (0 : ℝ) < t := by exact_mod_cast ht
    simp only [runningMean, ht.ne', ↓reduceIte]
    constructor
    · exact div_nonneg (sum_nonneg fun s _ => (hx s).1) htpos.le
    · rw [div_le_one htpos]
      calc ∑ s ∈ range t, x s ≤ ∑ _s ∈ range t, (1 : ℝ) := sum_le_sum fun s _ => (hx s).2
        _ = t := by simp
  have h :=
    MathlibExt.Analysis.Convex.OnlineGradientDescentStronglyConvex.ogd_regret_strongly_convex
    (E := ℝ) id (fun t a => (x t - a) ^ 2) (fun t a => 2 * (a - x t)) 2 2
    (runningMean (1 / 2) x) m n (by norm_num) (by norm_num) LipschitzWith.id rfl
    (fun t => by
      simp only [id, smul_eq_mul]
      rcases Nat.eq_zero_or_pos t with rfl | ht
      · simp [runningMean]
      have ht0 : t ≠ 0 := ht.ne'
      have htpos : (t : ℝ) ≠ 0 := by exact_mod_cast ht0
      simp only [runningMean, ht0, Nat.succ_ne_zero, ↓reduceIte, sum_range_succ]
      push_cast
      field_simp
      ring)
    (fun t => by
      simp only [RCLike.inner_apply, conj_trivial, Real.norm_eq_abs, sq_abs]
      nlinarith [sq_nonneg (m - runningMean (1 / 2) x t)])
    (fun t => by
      rw [Real.norm_eq_abs, abs_le]
      constructor <;> nlinarith [(hmem t).1, (hmem t).2, (hx t).1, (hx t).2])
    hn
  rw [(regret_spec _ x n).2.1]
  norm_num at h ⊢
  linarith

/-- Two tosses of a fair coin, as the $4$ equally likely points of `Fin 4`. -/
noncomputable def coinLaw : Measure (Fin 4) := (4⁻¹ : ENNReal) • Measure.count

instance : IsProbabilityMeasure coinLaw :=
  ⟨by simp [coinLaw, ENNReal.inv_mul_cancel]⟩

/-- The coin of day `t`: the last bit of the point on day `0`, the other bit after. -/
noncomputable def coin (t : ℕ) (ω : Fin 4) : ℝ :=
  if t = 0 then ((ω : ℕ) % 2 : ℕ) else ((ω : ℕ) / 2 : ℕ)

theorem integral_coinLaw (f : Fin 4 → ℝ) :
    ∫ ω, f ω ∂coinLaw = (f 0 + f 1 + f 2 + f 3) / 4 := by
  rw [coinLaw, integral_smul_measure, integral_count]
  simp [Fin.sum_univ_succ]
  ring

/-- Two fair coins and the first prediction `1/2`: the mean regret over two days is
`(1/2 - 1/2)^2 + 1/4 + 1/4 = 1/2`, and the $4$ sequences, each of probability `1/4`, have regrets
`1/4, 3/4, 3/4, 1/4`. -/
example : ∫ ω, regret (runningMean (1 / 2) fun t => coin t ω) (fun t => coin t ω) 2 ∂coinLaw =
    1 / 2 := by
  have hmean : ∀ t < 2, coinLaw[coin t] = 1 / 2 := fun t ht => by
    rw [integral_coinLaw]
    interval_cases t <;> simp [coin] <;> norm_num
  have hvar : ∀ t < 2, Var[coin t; coinLaw] = 1 / 4 := fun t ht => by
    rw [variance_eq_integral (measurable_of_finite _).aemeasurable, hmean t ht, integral_coinLaw]
    interval_cases t <;> simp [coin] <;> norm_num
  have hcov : ∀ s < 2, ∀ t < 2, s ≠ t → cov[coin s, coin t; coinLaw] = 0 := fun s hs t ht hst => by
    rw [covariance, hmean s hs, hmean t ht, integral_coinLaw]
    interval_cases s <;> interval_cases t <;> simp_all [coin] <;> norm_num
  have h := integral_regret_runningMean (P := coinLaw) (X := coin) (n := 2) (by norm_num) (1 / 2)
    (fun t _ => MemLp.of_discrete) hmean hvar hcov
  rw [h]
  norm_num

/-- The same mean regret by enumeration of all `4` sequences. -/
example : ∫ ω, regret (runningMean (1 / 2) fun t => coin t ω) (fun t => coin t ω) 2 ∂coinLaw =
    1 / 2 := by
  simp only [integral_coinLaw, regret_runningMean _ _ (show 1 ≤ 2 by norm_num)]
  simp [coin, runningMean]
  norm_num

end CSLibExtTest.MachineLearning.RunningMeanForecast
