/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Probability.Statistics.MeanOfWorstShare
public import Mathlib.Data.Fin.VecNotation
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Tests for the mean of the worst share of n runs

* The mean of the two smallest of $3, 1, 2$ is $3/2$; with one run it is that run.
* With $m = n$ the binomial term is $0$; with ten runs and the worst one it is $0.9^{10}$, between
  $0.348$ and $0.349$; with one hundred runs and the worst ten it is at most $3/20$.
* When each run is $0$ with probability $1/10$ and $1$ otherwise, independently, the mean of the
  worst tenth of the law is $0$, and the worst of ten runs is $0.9^{10}$ on average.
* A constant law $\delta_a$ with $a \in [0, 1]$ has worst-share mean $a$ and no bias.
* With one hundred runs and the worst ten, the variance is at most $1/4$ and a deviation of $1/2$
  above the mean has probability at most $e^{-1/2}$, for every law on $[0, 1]$.
-/

@[expose] public section

namespace MathlibExtTest.Probability.Statistics.MeanOfWorstShare

open MeasureTheory ProbabilityTheory Finset MathlibExt.Probability.Statistics.MeanOfWorstShare

/-- The mean of the two smallest of `3, 1, 2` is `3/2`: the objective at `t = 2` gives the lower
bound and the weights `(0, 1/2, 1/2)` the upper bound. -/
example : worstMean 2 ![(3 : ℝ), 1, 2] = 3 / 2 := by
  obtain ⟨hG, hL, -, -⟩ := worstMean_spec (n := 3) (m := 2) (by norm_num) (by norm_num) ![3, 1, 2]
  refine le_antisymm ?_ ?_
  · refine hL.2 ⟨![0, 1 / 2, 1 / 2], fun i => ?_, ?_, ?_⟩
    · fin_cases i <;> norm_num
    · simp [Fin.sum_univ_three]
      norm_num
    · simp [Fin.sum_univ_three]
      norm_num
  · have := hG.2 ⟨2, rfl⟩
    simp only [Fin.sum_univ_three] at this
    norm_num at this
    linarith

/-- With one run the mean of the worst share is that run. -/
example (x : Fin 1 → ℝ) : worstMean 1 x = x 0 := by
  have := (worstMean_spec (n := 1) (m := 1) le_rfl le_rfl x).2.2.1
  simpa using this

/-- With `m = n` there is no bias: the binomial term is `0`. -/
example (n : ℕ) (hn : 1 ≤ n) : unfilledShare n n = 0 := by
  have h := (integral_worstMean_bounds (μ := Measure.dirac (0 : ℝ)) (by simp) hn le_rfl).2.2.1
  have hnn : 0 ≤ unfilledShare n n := by
    unfold unfilledShare
    refine sum_nonneg fun k hk => ?_
    have h1 : (n : ℝ) / n ≤ 1 := div_le_one_of_le₀ le_rfl (Nat.cast_nonneg n)
    have : 0 ≤ 1 - (n : ℝ) / n := by linarith
    positivity
  have hzero : (1 - (n : ℝ) / n) / n = 0 := by
    have : (n : ℝ) ≠ 0 := by exact_mod_cast (by omega : n ≠ 0)
    rw [div_self this, sub_self, zero_div]
  rw [hzero, Real.sqrt_zero, zero_div] at h
  linarith

/-- With ten runs and the worst one, the binomial term is `0.9 ^ 10`, between `0.348` and
`0.349`. -/
example : unfilledShare 10 1 = (9 / 10 : ℝ) ^ 10 ∧ (0.348 : ℝ) < (9 / 10) ^ 10 ∧
    (9 / 10 : ℝ) ^ 10 < 0.349 := by
  refine ⟨?_, by norm_num, by norm_num⟩
  unfold unfilledShare
  simp [sum_range_succ]
  norm_num

/-- Each run is `0` with probability `1/10` and `1` otherwise, independently: the mean of the worst
tenth of the law is `0`, and the worst of ten runs is `0.9 ^ 10` on average. -/
example : worstShareMean ((ENNReal.ofReal ((1 : ℕ) / (10 : ℕ))) • Measure.dirac (0 : ℝ) +
      ENNReal.ofReal (1 - (1 : ℕ) / (10 : ℕ)) • Measure.dirac 1) ((1 : ℕ) / (10 : ℕ)) = 0 ∧
    ∫ x, worstMean 1 x ∂(Measure.pi fun _ : Fin 10 =>
      ((ENNReal.ofReal ((1 : ℕ) / (10 : ℕ))) • Measure.dirac (0 : ℝ) +
        ENNReal.ofReal (1 - (1 : ℕ) / (10 : ℕ)) • Measure.dirac 1)) = (9 / 10 : ℝ) ^ 10 := by
  obtain ⟨-, -, hc, hE⟩ := worstMean_two_point (n := 10) (m := 1) le_rfl (by norm_num)
  refine ⟨hc, ?_⟩
  rw [hE]
  unfold unfilledShare
  simp [sum_range_succ]
  norm_num

/-- A constant law `δ_a` with `a ∈ [0, 1]`: the mean of the worst share is `a` at every level, and
the mean of the `m` smallest of `n` runs is `a` on average, with no bias. -/
example (a : ℝ) (ha : a ∈ Set.Icc (0 : ℝ) 1) (n m : ℕ) (hm : 1 ≤ m) (hmn : m ≤ n) :
    worstShareMean (Measure.dirac a) (m / n) = a ∧
    ∫ x, worstMean m x ∂(Measure.pi fun _ : Fin n => Measure.dirac a) = a := by
  have hIcc : (Measure.dirac a) (Set.Icc 0 1) = 1 := Measure.dirac_apply_of_mem ha
  have hn : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have hα : (0 : ℝ) < m / n := by positivity
  have hα1 : (m : ℝ) / n ≤ 1 := by rw [div_le_one hn]; exact_mod_cast hmn
  obtain ⟨hG, hL, -, -⟩ := worstShareMean_spec hIcc hα hα1
  have hc : worstShareMean (Measure.dirac a) (m / n) = a := by
    refine le_antisymm ?_ ?_
    · have := hL.2 ⟨fun _ => (m : ℝ) / n, measurable_const, fun _ => ⟨hα.le, hα1⟩, by simp, rfl⟩
      simpa [hα.ne'] using this
    · have := hG.2 ⟨a, rfl⟩
      simpa using this
  refine ⟨hc, ?_⟩
  -- every run equals `a`, so the mean of the `m` smallest is `a` almost surely
  have hrun : ∀ᵐ x ∂(Measure.pi fun _ : Fin n => Measure.dirac a), ∀ i, x i = a := by
    rw [Filter.eventually_all]
    intro i
    exact (measurePreserving_eval (fun _ : Fin n => Measure.dirac a) i).quasiMeasurePreserving.ae
      ((ae_dirac_iff (measurableSet_singleton a)).2 rfl)
  have hae : ∀ᵐ x ∂(Measure.pi fun _ : Fin n => Measure.dirac a), worstMean m x = a := by
    filter_upwards [hrun] with x hx
    rw [show x = fun _ => a from funext hx]
    obtain ⟨⟨w, -, hsum, hv⟩, -⟩ := (worstMean_spec hm hmn fun _ => a).2.1
    rw [← hv, ← sum_mul, hsum, one_mul]
  rw [integral_congr_ae hae]
  simp

/-- The spread with one hundred runs and the worst ten: the variance is at most `100 / 400`, and a
deviation of `s = 1/2` above the mean has probability at most `exp (-1/2)`, for every law on
`[0, 1]`. -/
example (μ : Measure ℝ) [IsProbabilityMeasure μ] (hμ : μ (Set.Icc 0 1) = 1) :
    variance (worstMean 10) (Measure.pi fun _ : Fin 100 => μ) ≤ 1 / 4 ∧
    (Measure.pi fun _ : Fin 100 => μ).real
      {x | 1 / 2 ≤ worstMean 10 x - ∫ z, worstMean 10 z ∂(Measure.pi fun _ : Fin 100 => μ)} ≤
        Real.exp (-1 / 2) := by
  obtain ⟨hv, hu, -, -⟩ := worstMean_concentration (n := 100) hμ (m := 10) (by norm_num)
    (by norm_num)
  refine ⟨by norm_num at hv; linarith, ?_⟩
  have := hu (1 / 2) (by norm_num)
  norm_num at this ⊢
  exact this

/-- The bias bound with one hundred runs and the worst ten: at most `√(9/100) / 2 = 3/20`. -/
example : unfilledShare 100 10 ≤ 3 / 20 := by
  have h := (integral_worstMean_bounds (μ := Measure.dirac (0 : ℝ)) (n := 100) (by simp)
    (m := 10) (by norm_num) (by norm_num)).2.2.1
  have : Real.sqrt ((1 - ((10 : ℕ) : ℝ) / ((100 : ℕ) : ℝ)) / ((10 : ℕ) : ℝ)) = 3 / 10 := by
    rw [Real.sqrt_eq_iff_mul_self_eq_of_pos (by norm_num)]
    norm_num
  rw [this] at h
  linarith

end MathlibExtTest.Probability.Statistics.MeanOfWorstShare
