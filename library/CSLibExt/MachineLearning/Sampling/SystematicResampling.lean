/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import CSLibExt.Bioinformatics.CRNGridChoice
public import CSLibExt.MachineLearning.Sampling.PosteriorMonteCarlo
public import MathlibExt.Probability.WeightLaw
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.Algebra.Order.Chebyshev
import Mathlib.Tactic

/-!
# Systematic resampling

Particle methods replace $K$ weighted particles by $n$ equally weighted copies. Multinomial
resampling draws the $n$ copies independently from the weights. Systematic resampling uses one
uniform offset $u$ and the $n$ points $(k + u)/n$: particle $j$ gets one copy for each point in its
interval $(C_j, C_{j+1}]$ of the prefix sums of the weights, so that it gets $\lfloor n a_j \rfloor$
or $\lceil n a_j \rceil$ copies. Is it always better than multinomial resampling? It is unbiased,
and its mean squared error is at most $n$ times that of multinomial resampling, a factor that is
attained: systematic resampling can be $n$ times worse.

* `systematicCount`, `systematicEstimate`: the counts $N_j(u)$ and the estimate
  $S(u) = \frac1n \sum_j N_j(u) f_j$.
* `systematicCount_eq_floor_or_ceil`: each count is $\lfloor n a_j \rfloor$ or
  $\lceil n a_j \rceil$, and the counts sum to $n$.
* `integral_systematicEstimate`: with $u$ uniform on $(0, 1]$, $S$ has mean $\sum_j a_j f_j$.
* `integral_sq_systematicEstimate_sub_le`: the mean squared error is at most the variance of $f$
  under the weights.
* `integral_sq_systematicEstimate_sub_le_mul_variance`: it is at most $n$ times the variance of
  the mean of $n$ independent draws.
* `systematicEstimate_alternating`: $2n$ equal weights and alternating values $0, 1$ give the mean
  squared error $1/4$, $n$ times the variance $1/(4n)$ of the mean of $n$ independent draws.

**Reading.** Counts within one of $n a_j$ do not make systematic resampling better than independent
draws for every $f$. The variance of $f$ under the weights is the variance of $f$ at a single draw
from the weights, so the mean squared error of systematic resampling is at most that of a single
draw, and the alternating example reaches this value.

## References

* G. Kitagawa, *Monte Carlo filter and smoother for non-Gaussian nonlinear state space models*,
  Journal of Computational and Graphical Statistics 5 (1996).
* J. Carpenter, P. Clifford and P. Fearnhead, *Improved particle filter for nonlinear problems*,
  IEE Proceedings – Radar, Sonar and Navigation 146 (1999).
* R. Douc, O. Cappé and E. Moulines, *Comparison of resampling schemes for particle filtering*,
  Proceedings of the 4th International Symposium on Image and Signal Processing and Analysis
  (ISPA 2005).
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Set Finset
open Cslib.Bioinformatics.CRNGridChoice («prefix» prefix_mono prefix_total prefix_zero prefix_succ)

namespace Cslib.MachineLearning.Sampling

variable {K : ℕ}

/-- **Number of copies of particle $j$ in systematic resampling.** For real weights
$a_0, \dots, a_{K-1}$ with prefix sums $C_j = a_0 + \dots + a_{j-1}$, a natural number $n$, a real
$u$ and an index $j$, the number of $k \in \{0, \dots, n - 1\}$ with $C_j < (k + u)/n \le C_{j+1}$.
For nonnegative weights summing to $1$, $n \ge 1$ and $u \in (0, 1]$, it is the number of the $n$
points $(k + u)/n$ that fall in the interval $(C_j, C_{j+1}]$ of particle $j$.

Source: the counts of the systematic resampling scheme of G. Kitagawa, *Monte Carlo filter and
smoother for non-Gaussian nonlinear state space models*, Journal of Computational and Graphical
Statistics 5 (1996), and J. Carpenter, P. Clifford and P. Fearnhead, *Improved particle filter for
nonlinear problems*, IEE Proceedings – Radar, Sonar and Navigation 146 (1999); written here with one
offset $u \in (0, 1]$ and intervals closed on the right. -/
noncomputable def systematicCount (a : Fin K → ℝ) (n : ℕ) (u : ℝ) (j : Fin K) : ℕ :=
  ((Finset.range n).filter fun k : ℕ =>
    «prefix» a j < (k + u) / n ∧ (k + u) / n ≤ «prefix» a ((j : ℕ) + 1)).card

/-- **Estimate after systematic resampling.** For real weights $a_j$ and values $f_j$, a natural
number $n$ and a real $u$, the number $\frac1n \sum_j N_j(u) f_j$, where $N_j(u)$ is the number of
$k \in \{0, \dots, n - 1\}$ with $C_j < (k + u)/n \le C_{j+1}$ and $C_j = a_0 + \dots + a_{j-1}$.
For nonnegative weights summing to $1$, $n \ge 1$ and $u \in (0, 1]$, it is the mean of $f$ over the
$n$ particles kept by systematic resampling.

Source: the estimate after the systematic resampling scheme of G. Kitagawa, *Monte Carlo filter and
smoother for non-Gaussian nonlinear state space models*, Journal of Computational and Graphical
Statistics 5 (1996), and J. Carpenter, P. Clifford and P. Fearnhead, *Improved particle filter for
nonlinear problems*, IEE Proceedings – Radar, Sonar and Navigation 146 (1999); written here as a
function of the offset $u$. -/
noncomputable def systematicEstimate (a f : Fin K → ℝ) (n : ℕ) (u : ℝ) : ℝ :=
  (∑ j : Fin K, (systematicCount a n u j : ℝ) * f j) / n

-- The step function that takes the value `g j` on `(C_j, C_{j+1}]`.
private noncomputable def step (a g : Fin K → ℝ) (t : ℝ) : ℝ :=
  ∑ j : Fin K, if «prefix» a j < t ∧ t ≤ «prefix» a ((j : ℕ) + 1) then g j else 0

-- The estimate is the average of the step function at the `n` points.
private lemma systematicEstimate_eq (a f : Fin K → ℝ) (n : ℕ) (u : ℝ) :
    systematicEstimate a f n u = (∑ k ∈ range n, step a f ((k + u) / n)) / n := by
  unfold systematicEstimate step systematicCount
  congr 1
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Finset.card_filter, Nat.cast_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun k _ => ?_
  split_ifs <;> simp

-- Prefix sums of nonnegative weights summing to one lie in `[0, 1]`.
private lemma prefix_nonneg {a : Fin K → ℝ} (ha : ∀ j, 0 ≤ a j) (k : ℕ) : 0 ≤ «prefix» a k := by
  have h := prefix_mono a ha (Nat.zero_le k)
  rwa [prefix_zero] at h

-- At every `t ∈ (0, 1]` exactly one interval `(C_j, C_{j+1}]` contains `t`.
private lemma existsUnique_mem {a : Fin K → ℝ} (ha : ∀ j, 0 ≤ a j) (hsum : ∑ j, a j = 1)
    {t : ℝ} (ht : t ∈ Ioc (0 : ℝ) 1) :
    ∃ j : Fin K, («prefix» a j < t ∧ t ≤ «prefix» a ((j : ℕ) + 1)) ∧
      ∀ j' : Fin K, «prefix» a j' < t ∧ t ≤ «prefix» a ((j' : ℕ) + 1) → j' = j := by
  classical
  have hK : 0 < K := by
    rcases Nat.eq_zero_or_pos K with h | h
    · subst h
      simp at hsum
    · exact h
  have hex : ∃ k, k < K ∧ t ≤ «prefix» a (k + 1) := by
    refine ⟨K - 1, by omega, ?_⟩
    rw [show K - 1 + 1 = K by omega, prefix_total, hsum]
    exact ht.2
  set k := Nat.find hex with hk
  have hkspec := Nat.find_spec hex
  have hlow : «prefix» a k < t := by
    rcases Nat.eq_zero_or_pos k with h0 | hpos
    · rw [h0, prefix_zero]
      exact ht.1
    · have hmin := Nat.find_min hex (show k - 1 < k by omega)
      push Not at hmin
      have := hmin (by omega)
      rwa [show k - 1 + 1 = k by omega] at this
  refine ⟨⟨k, hkspec.1⟩, ⟨hlow, hkspec.2⟩, fun j' hj' => ?_⟩
  apply Fin.ext
  simp only
  rcases lt_trichotomy (j' : ℕ) k with h | h | h
  · exfalso
    have := Nat.find_min hex h
    exact this ⟨j'.isLt, hj'.2⟩
  · exact h
  · exfalso
    have hmono := prefix_mono a ha (show k + 1 ≤ (j' : ℕ) by omega)
    linarith [hj'.1, hkspec.2]

-- The step function is measurable and bounded by `∑ |g j|`.
private lemma measurable_step (a g : Fin K → ℝ) : Measurable (step a g) := by
  unfold step
  refine Finset.measurable_sum _ fun j _ => Measurable.ite ?_ measurable_const measurable_const
  exact (measurableSet_lt measurable_const measurable_id).inter
    (measurableSet_le measurable_id measurable_const)

private lemma abs_step_le (a g : Fin K → ℝ) (t : ℝ) : |step a g t| ≤ ∑ j, |g j| := by
  unfold step
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ => ?_)
  split_ifs <;> simp

-- A measurable function bounded by a constant is integrable on every interval.
private lemma intervalIntegrable_of_bound {h : ℝ → ℝ} (hm : Measurable h) {M : ℝ}
    (hM : ∀ t, |h t| ≤ M) (x y : ℝ) : IntervalIntegrable h volume x y := by
  refine (intervalIntegrable_const (c := M)).mono_fun' hm.aestronglyMeasurable ?_
  filter_upwards with t
  rw [Real.norm_eq_abs]
  exact hM t

-- The step function as a sum of indicator functions of the intervals `(C_j, C_{j+1}]`.
private lemma step_eq_sum_indicator (a g : Fin K → ℝ) : step a g = fun t =>
    ∑ j : Fin K, (Ioc («prefix» a j) («prefix» a ((j : ℕ) + 1))).indicator (fun _ => g j) t := by
  funext t
  unfold step
  refine Finset.sum_congr rfl fun j _ => ?_
  simp only [indicator, Set.mem_Ioc]

-- The integral of the step function over `(0, 1]` is the weighted sum.
private lemma integral_step {a : Fin K → ℝ} (ha : ∀ j, 0 ≤ a j) (hsum : ∑ j, a j = 1)
    (g : Fin K → ℝ) : ∫ t in (0 : ℝ)..1, step a g t = ∑ j, a j * g j := by
  rw [step_eq_sum_indicator, intervalIntegral.integral_finsetSum (fun j _ =>
    intervalIntegrable_of_bound (measurable_const.indicator measurableSet_Ioc) (M := |g j|)
      (fun t => by
        rw [indicator_apply]
        split_ifs <;> simp) 0 1)]
  refine Finset.sum_congr rfl fun j _ => ?_
  have hj := j.isLt
  have hle : «prefix» a j ≤ «prefix» a ((j : ℕ) + 1) := prefix_mono a ha (Nat.le_succ _)
  have h1 : «prefix» a ((j : ℕ) + 1) ≤ 1 := by
    have := prefix_mono a ha (show (j : ℕ) + 1 ≤ K by omega)
    rwa [prefix_total, hsum] at this
  have h0 := prefix_nonneg ha (j : ℕ)
  rw [intervalIntegral.integral_of_le zero_le_one,
    integral_indicator_const _ measurableSet_Ioc, measureReal_def,
    Measure.restrict_apply measurableSet_Ioc,
    inter_eq_left.2 (Ioc_subset_Ioc h0 h1), Real.volume_Ioc,
    ENNReal.toReal_ofReal (by linarith), prefix_succ a hj, smul_eq_mul]
  ring

-- Averaging the step function at the `n` points `(k + u)/n` and integrating over `u ∈ (0, 1]`
-- gives its integral.
private lemma integral_avg_step (a g : Fin K → ℝ) {n : ℕ} (hn : n ≠ 0) :
    ∫ u in (0 : ℝ)..1, (∑ k ∈ range n, step a g ((k + u) / n)) / n =
      ∫ t in (0 : ℝ)..1, step a g t := by
  have hn' : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hn
  have hint : ∀ (k : ℕ) (x y : ℝ),
      IntervalIntegrable (fun u => step a g ((k + u) / n)) volume x y :=
    fun k x y => intervalIntegrable_of_bound ((measurable_step a g).comp (by fun_prop))
      (fun t => abs_step_le a g _) x y
  rw [intervalIntegral.integral_div, intervalIntegral.integral_finsetSum (fun k _ => hint k 0 1)]
  have hk : ∀ k : ℕ, ∫ u in (0 : ℝ)..1, step a g ((k + u) / n) =
      n * ∫ t in ((k : ℝ) / n)..((k + 1 : ℕ) : ℝ) / n, step a g t := by
    intro k
    have := intervalIntegral.integral_comp_div_add (f := step a g) (a := 0) (b := 1) hn'
      ((k : ℝ) / n)
    have e : (fun u => step a g ((k + u) / n)) = fun u => step a g (u / n + k / n) := by
      funext u
      congr 1
      field_simp
      ring
    rw [e, this, smul_eq_mul]
    congr 2
    · simp
    · push_cast
      field_simp
      ring
  simp_rw [hk]
  rw [← Finset.mul_sum, intervalIntegral.sum_integral_adjacent_intervals
    (a := fun k : ℕ => (k : ℝ) / n) (fun k _ => intervalIntegrable_of_bound (measurable_step a g)
      (abs_step_le a g) _ _)]
  simp only [Nat.cast_zero, zero_div]
  rw [div_self hn']
  field_simp

-- The average of the step function at the `n` points is measurable and bounded.
private lemma measurable_avg_step (a g : Fin K → ℝ) (n : ℕ) :
    Measurable fun u : ℝ => (∑ k ∈ range n, step a g ((k + u) / n)) / n :=
  (Finset.measurable_sum _ fun _ _ => (measurable_step a g).comp (by fun_prop)).div_const _

private lemma abs_avg_step_le (a g : Fin K → ℝ) (n : ℕ) (u : ℝ) :
    |(∑ k ∈ range n, step a g ((k + u) / n)) / n| ≤ ∑ j, |g j| := by
  rcases Nat.eq_zero_or_pos n with h | h
  · subst h
    simp only [range_zero, sum_empty, Nat.cast_zero, div_zero, abs_zero]
    exact Finset.sum_nonneg fun j _ => abs_nonneg _
  · have hn : (0 : ℝ) < n := Nat.cast_pos.2 h
    rw [abs_div, abs_of_pos hn, div_le_iff₀ hn]
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    calc ∑ k ∈ range n, |step a g ((k + u) / n)| ≤ ∑ _k ∈ range n, ∑ j, |g j| :=
          Finset.sum_le_sum fun k _ => abs_step_le a g _
      _ = (∑ j, |g j|) * n := by rw [sum_const, card_range, nsmul_eq_mul, mul_comm]

-- At a point of `(0, 1]` every step function takes its value on the one interval containing it.
private lemma step_eq_of_mem {a : Fin K → ℝ} (ha : ∀ j, 0 ≤ a j) (hsum : ∑ j, a j = 1)
    {t : ℝ} (ht : t ∈ Ioc (0 : ℝ) 1) :
    ∃ j : Fin K, ∀ h : Fin K → ℝ, step a h t = h j := by
  classical
  obtain ⟨j, hj, huniq⟩ := existsUnique_mem ha hsum ht
  refine ⟨j, fun h => ?_⟩
  unfold step
  rw [Finset.sum_eq_single j]
  · simp [hj]
  · intro j' _ hne
    simp only [ite_eq_right_iff]
    intro h'
    exact absurd (huniq j' h') hne
  · simp

/-- **For nonnegative weights summing to $1$ and $n \ge 1$, the estimate after systematic resampling
with a uniform offset on $(0, 1]$ has mean $\sum_j a_j f_j$.** Let $a_0, \dots, a_{K-1}$ be
nonnegative weights with $\sum_j a_j = 1$, $C_j = a_0 + \dots + a_{j-1}$ their prefix sums (so
$C_0 = 0$ and $C_K = 1$), $n \ge 1$ and $u \in (0, 1]$. Systematic resampling places the $n$ points
$(k + u)/n$, $k = 0, \dots, n - 1$, and gives particle $j$ one copy for each point in
$(C_j, C_{j+1}]$; $N_j(u)$ is its number of copies. For values $f_j$ let
$S(u) = \frac1n \sum_j N_j(u) f_j$. Then $\int_0^1 S(u)\,du = \sum_j a_j f_j$; the integral is the
mean of $S(U)$ for $U$ uniform on $(0, 1]$.

Source: in substance, unbiasedness of systematic resampling is in G. Kitagawa, *Monte Carlo filter
and smoother for non-Gaussian nonlinear state space models*, Journal of Computational and Graphical
Statistics 5 (1996), and J. Carpenter, P. Clifford and P. Fearnhead, *Improved particle filter for
nonlinear problems*, IEE Proceedings – Radar, Sonar and Navigation 146 (1999). Derived here: this
proof. -/
theorem integral_systematicEstimate {a : Fin K → ℝ} (ha : ∀ j, 0 ≤ a j) (hsum : ∑ j, a j = 1)
    (f : Fin K → ℝ) {n : ℕ} (hn : n ≠ 0) :
    ∫ u in (0 : ℝ)..1, systematicEstimate a f n u = ∑ j, a j * f j := by
  simp_rw [systematicEstimate_eq]
  rw [integral_avg_step a f hn, integral_step ha hsum]

/-- **For nonnegative weights summing to $1$ and $n \ge 1$, the mean squared error of systematic
resampling is at most the variance of $f$ under the weights.** Let $a_0, \dots, a_{K-1}$ be
nonnegative weights with $\sum_j a_j = 1$, $C_j = a_0 + \dots + a_{j-1}$ their prefix sums (so
$C_0 = 0$ and $C_K = 1$), $n \ge 1$ and $u \in (0, 1]$. Systematic resampling places the $n$ points
$(k + u)/n$, $k = 0, \dots, n - 1$, and gives particle $j$ one copy for each point in
$(C_j, C_{j+1}]$; $N_j(u)$ is its number of copies. For values $f_j$ let
$S(u) = \frac1n \sum_j N_j(u) f_j$ and $m = \sum_j a_j f_j$. Then
$\int_0^1 (S(u) - m)^2\,du \le \sum_j a_j (f_j - m)^2$.

Source: derived here. -/
theorem integral_sq_systematicEstimate_sub_le {a : Fin K → ℝ} (ha : ∀ j, 0 ≤ a j)
    (hsum : ∑ j, a j = 1) (f : Fin K → ℝ) {n : ℕ} (hn : n ≠ 0) :
    ∫ u in (0 : ℝ)..1, (systematicEstimate a f n u - ∑ j, a j * f j) ^ 2 ≤
      ∑ j, a j * (f j - ∑ i, a i * f i) ^ 2 := by
  set m := ∑ i, a i * f i with hm
  set g : Fin K → ℝ := fun j => (f j - m) ^ 2 with hg
  have hn' : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hn
  have hnpos : (0 : ℝ) < n := lt_of_le_of_ne (Nat.cast_nonneg n) (Ne.symm hn')
  have hpart : ∀ t ∈ Ioc (0 : ℝ) 1, (step a f t - m) ^ 2 = step a g t := by
    intro t ht
    obtain ⟨j, hj⟩ := step_eq_of_mem ha hsum ht
    rw [hj f, hj g]
  have hpt : ∀ u ∈ Ioc (0 : ℝ) 1, ∀ k ∈ range n, ((k : ℝ) + u) / n ∈ Ioc (0 : ℝ) 1 := by
    intro u hu k hk
    have hk' : (k : ℝ) + 1 ≤ n := by exact_mod_cast (Finset.mem_range.1 hk)
    constructor
    · exact div_pos (by linarith [hu.1, (Nat.cast_nonneg k : (0 : ℝ) ≤ k)]) hnpos
    · rw [div_le_one hnpos]
      linarith [hu.2]
  have hbound : ∀ u ∈ Ioc (0 : ℝ) 1, (systematicEstimate a f n u - m) ^ 2 ≤
      (∑ k ∈ range n, step a g ((k + u) / n)) / n := by
    intro u hu
    rw [systematicEstimate_eq]
    have e : (∑ k ∈ range n, step a f ((k + u) / n)) / n - m =
        (∑ k ∈ range n, (step a f ((k + u) / n) - m)) / n := by
      rw [Finset.sum_sub_distrib, sum_const, card_range, nsmul_eq_mul]
      field_simp
    rw [e]
    have := sum_div_card_sq_le_sum_sq_div_card (s := range n)
      (f := fun k : ℕ => step a f ((k + u) / n) - m)
    rw [card_range] at this
    refine this.trans (le_of_eq ?_)
    congr 1
    exact Finset.sum_congr rfl fun k hk => hpart _ (hpt u hu k hk)
  have hint1 : IntervalIntegrable (fun u => (systematicEstimate a f n u - m) ^ 2) volume 0 1 := by
    simp_rw [systematicEstimate_eq]
    refine intervalIntegrable_of_bound (((measurable_avg_step a f n).sub_const m).pow_const 2)
      (M := (∑ j, |f j| + |m|) ^ 2) (fun u => ?_) 0 1
    rw [abs_pow]
    have h1 := abs_avg_step_le a f n u
    have h2 : |(∑ k ∈ range n, step a f ((k + u) / n)) / n - m| ≤ ∑ j, |f j| + |m| :=
      (abs_sub _ _).trans (by linarith)
    exact pow_le_pow_left₀ (abs_nonneg _) h2 2
  have hint2 : IntervalIntegrable (fun u => (∑ k ∈ range n, step a g ((k + u) / n)) / n)
      volume 0 1 :=
    intervalIntegrable_of_bound (measurable_avg_step a g n) (abs_avg_step_le a g n) 0 1
  calc ∫ u in (0 : ℝ)..1, (systematicEstimate a f n u - m) ^ 2
      ≤ ∫ u in (0 : ℝ)..1, (∑ k ∈ range n, step a g ((k + u) / n)) / n := by
        rw [intervalIntegral.integral_of_le zero_le_one,
          intervalIntegral.integral_of_le zero_le_one]
        exact setIntegral_mono_on hint1.1 hint2.1 measurableSet_Ioc hbound
    _ = ∑ j, a j * g j := by rw [integral_avg_step a g hn, integral_step ha hsum]

-- `⌊α + x⌋ - ⌊α⌋` is `⌊x⌋` or `⌈x⌉`.
private lemma floor_add_sub_floor (α x : ℝ) :
    ⌊α + x⌋ - ⌊α⌋ = ⌊x⌋ ∨ ⌊α + x⌋ - ⌊α⌋ = ⌈x⌉ := by
  have h1 := Int.le_floor_add α x
  have h2 := Int.le_floor_add_floor α x
  rcases Int.fract_eq_zero_or_add_one_sub_ceil x with hf | hf
  · left
    have hx : x = (⌊x⌋ : ℝ) := by
      have := Int.floor_add_fract x
      linarith
    rw [hx, Int.floor_add_intCast, Int.floor_intCast]
    ring
  · by_cases h : ⌊α + x⌋ - ⌊α⌋ = ⌊x⌋
    · exact Or.inl h
    · right
      have hfx : Int.fract x = x - ⌊x⌋ := rfl
      have hceil : ⌈x⌉ = ⌊x⌋ + 1 := by
        have hpos : 0 < Int.fract x := by
          rcases (Int.fract_nonneg x).lt_or_eq with hp | hp
          · exact hp
          · exfalso
            have hx : x = (⌊x⌋ : ℝ) := by linarith [Int.floor_add_fract x]
            apply h
            rw [hx, Int.floor_add_intCast, Int.floor_intCast]
            ring
        rw [Int.ceil_eq_iff]
        push_cast
        constructor
        · linarith
        · linarith [Int.fract_lt_one x]
      omega

/-- **For nonnegative weights summing to $1$, $n \ge 1$ and $u \in (0, 1]$, systematic resampling
gives each particle $j$ either $\lfloor n a_j \rfloor$ or $\lceil n a_j \rceil$ copies, and $n$
copies in all.** Let $a_0, \dots, a_{K-1}$ be nonnegative weights with $\sum_j a_j = 1$,
$C_j = a_0 + \dots + a_{j-1}$ their prefix sums (so $C_0 = 0$ and $C_K = 1$), $n \ge 1$ and
$u \in (0, 1]$. Systematic resampling places the $n$ points $(k + u)/n$, $k = 0, \dots, n - 1$, and
gives particle $j$ one copy for each point in $(C_j, C_{j+1}]$; $N_j(u)$ is its number of copies.
Then:

1. $N_j(u) = \lfloor n a_j \rfloor$ or $N_j(u) = \lceil n a_j \rceil$ for every $j$;
2. $\sum_j N_j(u) = n$.

Source: derived here, with its proof, for the systematic resampling scheme of G. Kitagawa, *Monte
Carlo filter and smoother for non-Gaussian nonlinear state space models*, Journal of Computational
and Graphical Statistics 5 (1996), and J. Carpenter, P. Clifford and P. Fearnhead, *Improved
particle filter for nonlinear problems*, IEE Proceedings – Radar, Sonar and Navigation 146 (1999).
-/
theorem systematicCount_eq_floor_or_ceil {a : Fin K → ℝ} (ha : ∀ j, 0 ≤ a j)
    (hsum : ∑ j, a j = 1) {n : ℕ} (hn : 0 < n) {u : ℝ} (hu : u ∈ Ioc (0 : ℝ) 1) :
    (∀ j, ((systematicCount a n u j : ℕ) : ℤ) = ⌊n * a j⌋ ∨
      ((systematicCount a n u j : ℕ) : ℤ) = ⌈n * a j⌉) ∧
    ∑ j, systematicCount a n u j = n := by
  have hn' : (0 : ℝ) < n := Nat.cast_pos.2 hn
  have hmem : ∀ k ∈ range n, ((k : ℝ) + u) / n ∈ Ioc (0 : ℝ) 1 := by
    intro k hk
    have hk' : (k : ℝ) + 1 ≤ n := by exact_mod_cast (Finset.mem_range.1 hk)
    constructor
    · exact div_pos (by linarith [hu.1, (Nat.cast_nonneg k : (0 : ℝ) ≤ k)]) hn'
    · rw [div_le_one hn']
      linarith [hu.2]
  refine ⟨fun j => ?_, ?_⟩
  · have hj := j.isLt
    have h0 := prefix_nonneg ha (j : ℕ)
    have h1 : «prefix» a ((j : ℕ) + 1) ≤ 1 := by
      have := prefix_mono a ha (show (j : ℕ) + 1 ≤ K by omega)
      rwa [prefix_total, hsum] at this
    set α : ℝ := n * «prefix» a j - u with hα
    set β : ℝ := n * «prefix» a ((j : ℕ) + 1) - u with hβ
    have hβα : β = α + n * a j := by
      rw [hα, hβ, prefix_succ a hj]
      ring
    -- the count is the number of integers in `(α, β]`
    have hcount : ((systematicCount a n u j : ℕ) : ℤ) = ⌊β⌋ - ⌊α⌋ := by
      have hαfl : -1 ≤ ⌊α⌋ := by
        rw [Int.le_floor]
        push_cast
        nlinarith [hu.2]
      have hβfl : ⌊β⌋ < n := by
        rw [Int.floor_lt]
        push_cast
        nlinarith [hu.1]
      have hle : ⌊α⌋ ≤ ⌊β⌋ := Int.floor_mono (by rw [hβα]; nlinarith [ha j])
      have hcard : systematicCount a n u j = (Finset.Ioc ⌊α⌋ ⌊β⌋).card := by
        unfold systematicCount
        refine Finset.card_bij (fun (k : ℕ) _ => (k : ℤ)) ?_ ?_ ?_
        · intro k hk
          simp only [Finset.mem_filter, Finset.mem_range] at hk
          rw [Finset.mem_Ioc, Int.floor_lt, Int.le_floor]
          push_cast
          obtain ⟨_, hl, hr⟩ := hk
          rw [lt_div_iff₀ hn'] at hl
          rw [div_le_iff₀ hn'] at hr
          constructor <;> [rw [hα]; rw [hβ]] <;> linarith
        · intro k₁ _ k₂ _ h
          exact_mod_cast h
        · intro z hz
          rw [Finset.mem_Ioc] at hz
          have hz0 : 0 ≤ z := by omega
          refine ⟨z.toNat, ?_, by simp [Int.toNat_of_nonneg hz0]⟩
          simp only [Finset.mem_filter, Finset.mem_range]
          have hzc : ((z.toNat : ℕ) : ℝ) = (z : ℝ) := by
            exact_mod_cast Int.toNat_of_nonneg hz0
          refine ⟨by omega, ?_, ?_⟩
          · rw [lt_div_iff₀ hn', hzc]
            have := (Int.floor_lt).1 hz.1
            rw [hα] at this
            linarith
          · rw [div_le_iff₀ hn', hzc]
            have := (Int.le_floor).1 hz.2
            rw [hβ] at this
            linarith
      rw [hcard, Int.card_Ioc, Int.toNat_of_nonneg (by omega)]
    rw [hcount, hβα]
    exact floor_add_sub_floor α (n * a j)
  · classical
    unfold systematicCount
    simp_rw [Finset.card_filter]
    rw [Finset.sum_comm]
    have : ∀ k ∈ range n, (∑ j : Fin K, if «prefix» a j < ((k : ℝ) + u) / n ∧
        ((k : ℝ) + u) / n ≤ «prefix» a ((j : ℕ) + 1) then 1 else 0) = 1 := by
      intro k hk
      obtain ⟨j, hj, huniq⟩ := existsUnique_mem ha hsum (hmem k hk)
      rw [Finset.sum_eq_single j]
      · simp [hj]
      · intro j' _ hne
        simp only [ite_eq_right_iff]
        intro h'
        exact absurd (huniq j' h') hne
      · simp
    rw [Finset.sum_congr rfl this]
    simp

-- The variance of a function under the weight law is the weighted sum of squared deviations.
private lemma variance_weightLaw {a : Fin K → ℝ} (ha : ∀ j, 0 ≤ a j) (hsum : ∑ j, a j = 1)
    (f : Fin K → ℝ) :
    variance f (MathlibExt.Probability.weightLaw a) = ∑ j, a j * (f j - ∑ i, a i * f i) ^ 2 := by
  have : IsProbabilityMeasure (MathlibExt.Probability.weightLaw a) :=
    MathlibExt.Probability.isProbabilityMeasure_weightLaw a ha hsum
  rw [variance_eq_integral (measurable_of_finite f).aemeasurable,
    MathlibExt.Probability.integral_weightLaw a ha, MathlibExt.Probability.integral_weightLaw a ha]

/-- **For nonnegative weights summing to $1$ and $n \ge 1$, the mean squared error of systematic
resampling is at most $n$ times the variance of the mean of $f$ over $n$ independent draws from the
weights.** Let $a_0, \dots, a_{K-1}$ be nonnegative weights with $\sum_j a_j = 1$,
$C_j = a_0 + \dots + a_{j-1}$ their prefix sums (so $C_0 = 0$ and $C_K = 1$), $n \ge 1$ and
$u \in (0, 1]$. Systematic resampling places the $n$ points $(k + u)/n$, $k = 0, \dots, n - 1$, and
gives particle $j$ one copy for each point in $(C_j, C_{j+1}]$; $N_j(u)$ is its number of copies.
For values $f_j$ let $S(u) = \frac1n \sum_j N_j(u) f_j$ and $m = \sum_j a_j f_j$. Let
$X_0, X_1, \dots$ be measurable, mutually independent under a measure $\mu$, each with the law that
gives mass $a_j$ to $j$, and let $M_n$ be the mean of $f(X_0), \dots, f(X_{n-1})$, the estimate of
multinomial resampling. Then $\int_0^1 (S(u) - m)^2\,du \le n \operatorname{Var}_\mu M_n$.

Source: the comparison of resampling schemes is the subject of R. Douc, O. Cappé and E. Moulines,
*Comparison of resampling schemes for particle filtering*, Proceedings of the 4th International
Symposium on Image and Signal Processing and Analysis (ISPA 2005). Derived here: this bound. -/
theorem integral_sq_systematicEstimate_sub_le_mul_variance {a : Fin K → ℝ} (ha : ∀ j, 0 ≤ a j)
    (hsum : ∑ j, a j = 1) (f : Fin K → ℝ) {n : ℕ} (hn : n ≠ 0) {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} {X : ℕ → Ω → Fin K} (hX : ∀ i, Measurable (X i))
    (hlaw : ∀ i, μ.map (X i) = MathlibExt.Probability.weightLaw a) (hind : iIndepFun X μ) :
    ∫ u in (0 : ℝ)..1, (systematicEstimate a f n u - ∑ j, a j * f j) ^ 2 ≤
      n * variance (mcEstimate f X n) μ := by
  have : IsProbabilityMeasure (MathlibExt.Probability.weightLaw a) :=
    MathlibExt.Probability.isProbabilityMeasure_weightLaw a ha hsum
  have hmem : MemLp f 2 (MathlibExt.Probability.weightLaw a) :=
    MemLp.of_bound (measurable_of_finite f).aestronglyMeasurable (∑ j, |f j|)
      (Filter.Eventually.of_forall fun j => by
        rw [Real.norm_eq_abs]
        exact Finset.single_le_sum (f := fun j => |f j|) (fun i _ => abs_nonneg _)
          (Finset.mem_univ j))
  rw [variance_mcEstimate (measurable_of_finite f) hmem hX hlaw hind hn,
    variance_weightLaw ha hsum, mul_div_cancel₀ _ (Nat.cast_ne_zero.2 hn)]
  exact integral_sq_systematicEstimate_sub_le ha hsum f hn

-- A step function at a point of the interval `(C_j, C_{j+1}]` takes the value `g j`.
private lemma step_eq_of_mem_Ioc {a : Fin K → ℝ} (ha : ∀ j, 0 ≤ a j) {t : ℝ} {j : Fin K}
    (hj : «prefix» a j < t ∧ t ≤ «prefix» a ((j : ℕ) + 1)) (g : Fin K → ℝ) :
    step a g t = g j := by
  classical
  unfold step
  rw [Finset.sum_eq_single j]
  · simp [hj]
  · intro j' _ hne
    simp only [ite_eq_right_iff]
    intro h'
    exfalso
    rcases lt_or_gt_of_ne (Fin.val_injective.ne hne) with h | h
    · have := prefix_mono a ha (show (j' : ℕ) + 1 ≤ j by omega)
      linarith [h'.2, hj.1]
    · have := prefix_mono a ha (show (j : ℕ) + 1 ≤ j' by omega)
      linarith [h'.1, hj.2]
  · simp

-- Prefix sums of equal weights `1/(2n)`.
private lemma prefix_const {n : ℕ} {j : ℕ} (hj : j ≤ 2 * n) :
    «prefix» (fun _ : Fin (2 * n) => 1 / (2 * n : ℝ)) j = j / (2 * n) := by
  induction j with
  | zero => simp [prefix_zero]
  | succ k ih =>
    rw [prefix_succ _ (by omega), ih (by omega)]
    push_cast
    ring

-- The sum of the parities of `0, …, 2n - 1` is `n`.
private lemma sum_parity (n : ℕ) : ∑ j : Fin (2 * n), (((j : ℕ) % 2 : ℕ) : ℝ) = n := by
  rw [Fin.sum_univ_eq_sum_range (fun j => (((j % 2 : ℕ)) : ℝ)) (2 * n)]
  induction n with
  | zero => simp
  | succ k ih =>
    rw [show 2 * (k + 1) = 2 * k + 1 + 1 by ring, Finset.sum_range_succ, Finset.sum_range_succ,
      ih]
    have h1 : (2 * k) % 2 = 0 := by omega
    have h2 : (2 * k + 1) % 2 = 1 := by omega
    rw [h1, h2]
    push_cast
    ring

/-- **For $n \ge 1$, $2n$ particles of weight $1/(2n)$ and the values $f_j = j \bmod 2$, the mean
squared error of systematic resampling is $1/4$, $n$ times the variance $1/(4n)$ of the mean of $n$
independent draws.** Let $n \ge 1$, $a_j = 1/(2n)$ and $f_j = j \bmod 2$ for $j = 0, \dots, 2n - 1$,
and let $S(u)$ be the estimate after systematic resampling with offset $u$. Let $X_0, X_1, \dots$ be
measurable, mutually independent under a measure $\mu$, each with the law that gives mass $1/(2n)$
to every $j$, and let $M_n$ be the mean of $f(X_0), \dots, f(X_{n-1})$. Then:

1. $\sum_j a_j f_j = 1/2$;
2. $\int_0^1 (S(u) - 1/2)^2\,du = 1/4$;
3. $\operatorname{Var}_\mu M_n = 1/(4n)$.

Source: in substance, that systematic resampling can have a larger mean squared error than
multinomial resampling is shown by a counterexample in R. Douc, O. Cappé and E. Moulines,
*Comparison of resampling schemes for particle filtering*, Proceedings of the 4th International
Symposium on Image and Signal Processing and Analysis (ISPA 2005). Derived here: this example, with
the factor $n$, and its proof. -/
theorem systematicEstimate_alternating {n : ℕ} (hn : n ≠ 0) {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} {X : ℕ → Ω → Fin (2 * n)} (hX : ∀ i, Measurable (X i))
    (hlaw : ∀ i, μ.map (X i) = MathlibExt.Probability.weightLaw (fun _ => 1 / (2 * n : ℝ)))
    (hind : iIndepFun X μ) :
    ∑ j : Fin (2 * n), 1 / (2 * n : ℝ) * (((j : ℕ) % 2 : ℕ) : ℝ) = 1 / 2 ∧
    ∫ u in (0 : ℝ)..1, (systematicEstimate (fun _ : Fin (2 * n) => 1 / (2 * n : ℝ))
      (fun j : Fin (2 * n) => (((j : ℕ) % 2 : ℕ) : ℝ)) n u - 1 / 2) ^ 2 = 1 / 4 ∧
    variance (mcEstimate (fun j : Fin (2 * n) => (((j : ℕ) % 2 : ℕ) : ℝ)) X n) μ =
      1 / (4 * n) := by
  set a : Fin (2 * n) → ℝ := fun _ => 1 / (2 * n : ℝ) with ha_def
  set f : Fin (2 * n) → ℝ := fun j => (((j : ℕ) % 2 : ℕ) : ℝ) with hf_def
  have hn' : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hn
  have hnpos : (0 : ℝ) < n := lt_of_le_of_ne (Nat.cast_nonneg n) (Ne.symm hn')
  have ha : ∀ j, 0 ≤ a j := fun _ => by positivity
  have hsum : ∑ j, a j = 1 := by
    simp only [ha_def, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    push_cast
    field_simp
  have hmean : ∑ j, a j * f j = 1 / 2 := by
    rw [← Finset.mul_sum, sum_parity]
    field_simp
  refine ⟨hmean, ?_, ?_⟩
  · have hval : ∀ u ∈ Ioc (0 : ℝ) 1, (systematicEstimate a f n u - 1 / 2) ^ 2 = 1 / 4 := by
      intro u hu
      rw [systematicEstimate_eq]
      have hk : ∀ k ∈ range n, step a f (((k : ℝ) + u) / n) = if u ≤ 1 / 2 then 0 else 1 := by
        intro k hk
        have hkn : k < n := Finset.mem_range.1 hk
        split_ifs with h
        · have hj : 2 * k < 2 * n := by omega
          have := step_eq_of_mem_Ioc ha (j := ⟨2 * k, hj⟩) (t := ((k : ℝ) + u) / n) ?_ f
          · rw [this, hf_def]
            simp
          · simp only
            rw [prefix_const (by omega), prefix_const (by omega)]
            push_cast
            constructor
            · rw [div_lt_div_iff₀ (by positivity) hnpos]
              nlinarith [hu.1]
            · rw [div_le_div_iff₀ hnpos (by positivity)]
              nlinarith
        · push Not at h
          have hj : 2 * k + 1 < 2 * n := by omega
          have := step_eq_of_mem_Ioc ha (j := ⟨2 * k + 1, hj⟩) (t := ((k : ℝ) + u) / n) ?_ f
          · rw [this, hf_def]
            simp only
            rw [show (2 * k + 1) % 2 = 1 by omega]
            simp
          · simp only
            rw [prefix_const (by omega), prefix_const (by omega)]
            push_cast
            constructor
            · rw [div_lt_div_iff₀ (by positivity) hnpos]
              nlinarith
            · rw [div_le_div_iff₀ hnpos (by positivity)]
              nlinarith [hu.2]
      rw [Finset.sum_congr rfl hk, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
      split_ifs <;> field_simp <;> norm_num
    rw [intervalIntegral.integral_of_le zero_le_one,
      setIntegral_congr_fun measurableSet_Ioc hval, setIntegral_const, measureReal_def,
      Real.volume_Ioc]
    norm_num
  · have : IsProbabilityMeasure (MathlibExt.Probability.weightLaw a) :=
      MathlibExt.Probability.isProbabilityMeasure_weightLaw a ha hsum
    have hmem : MemLp f 2 (MathlibExt.Probability.weightLaw a) :=
      MemLp.of_bound (measurable_of_finite f).aestronglyMeasurable (∑ j, |f j|)
        (Filter.Eventually.of_forall fun j => by
          rw [Real.norm_eq_abs]
          exact Finset.single_le_sum (f := fun j => |f j|) (fun i _ => abs_nonneg _)
            (Finset.mem_univ j))
    rw [variance_mcEstimate (measurable_of_finite f) hmem hX hlaw hind hn,
      variance_weightLaw ha hsum, hmean]
    have hterm : ∀ j : Fin (2 * n), a j * (f j - 1 / 2) ^ 2 = 1 / (8 * n) := by
      intro j
      simp only [ha_def, hf_def]
      rcases Nat.mod_two_eq_zero_or_one (j : ℕ) with h | h <;> rw [h] <;> push_cast <;>
        field_simp <;> ring
    rw [Finset.sum_congr rfl fun j _ => hterm j, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul]
    push_cast
    field_simp
    ring

end Cslib.MachineLearning.Sampling
