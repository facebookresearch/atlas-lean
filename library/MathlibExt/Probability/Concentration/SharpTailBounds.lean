/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Probability.Moments.Variance
import MathlibExt.Probability.Concentration.Cantelli
import Mathlib.Tactic

/-!
# Markov, Chebyshev and Cantelli are attained: laws with at most three atoms

Markov's, Chebyshev's and Cantelli's inequalities bound a tail probability by a mean or a variance.
Can a law of the class reach the bound? Yes: for each inequality one law with at most three atoms
attains it, so for that class of laws the bound cannot be improved.

**Setting.** The laws are probability measures $\nu$ on $\mathbb{R}$; $\mathbb{E}$ is the integral
against $\nu$, and $\delta_x$ is the point mass at $x$.

* `markov_isGreatest`: among the laws on $[0, \infty)$ with mean $m \ge 0$, the greatest value of
  $P(X \ge a)$, $a > 0$, is $\min(1, m/a)$.
* `chebyshev_isGreatest`: among the laws on $\mathbb{R}$ with variance exactly $\sigma^2$,
  $\sigma \ge 0$, the greatest value of $P(|X - \mathbb{E} X| \ge c)$, $c > 0$, is
  $\min(1, \sigma^2/c^2)$.
* `cantelli_isGreatest`: among the laws on $\mathbb{R}$ with variance exactly $\sigma^2$, the
  greatest value of $P(X - \mathbb{E} X \ge t)$, $t > 0$, is $\sigma^2/(\sigma^2 + t^2)$.

**Reading.** A law on $[0, \infty)$ with mean $1$ can put probability $1/2$ at or above $2$, and no
more; a law with variance $1$ can put probability $1/4$ at distance at least $2$ from its mean,
and probability $1/5$ at least $2$ above it (tests).

## References

* F. P. Cantelli, 1928, for the one-sided bound.
-/

@[expose] public section

namespace MathlibExt.Probability.Concentration.SharpTailBounds

open MeasureTheory ProbabilityTheory

/-! ### Laws with finitely many atoms -/

-- The law with the weights `w k ≥ 0` at the points `x k`.
private noncomputable def atoms {m : ℕ} (w x : Fin m → ℝ) : Measure ℝ :=
  ∑ k, ENNReal.ofReal (w k) • Measure.dirac (x k)

variable {m : ℕ} {w x : Fin m → ℝ}

-- The mass of a measurable set.
private lemma atoms_apply {S : Set ℝ} (hS : MeasurableSet S) :
    atoms w x S = ∑ k, ENNReal.ofReal (w k) * S.indicator 1 (x k) := by
  rw [← lintegral_indicator_one hS, atoms, lintegral_finsetSum_measure]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [lintegral_smul_measure, lintegral_dirac, smul_eq_mul]

-- Weights of sum `1` give a probability measure.
private lemma isProbabilityMeasure_atoms (hw : ∀ k, 0 ≤ w k) (h1 : ∑ k, w k = 1) :
    IsProbabilityMeasure (atoms w x) := by
  refine ⟨?_⟩
  rw [atoms_apply MeasurableSet.univ]
  simp only [Set.indicator_univ, Pi.one_apply, mul_one]
  rw [← ENNReal.ofReal_sum_of_nonneg fun k _ => hw k, h1, ENNReal.ofReal_one]

-- The integral of a function is the weighted sum of its values.
private lemma integral_atoms (hw : ∀ k, 0 ≤ w k) (f : ℝ → ℝ) :
    ∫ y, f y ∂(atoms w x) = ∑ k, w k * f (x k) := by
  rw [atoms, integral_finsetSum_measure fun k _ =>
    (integrable_dirac (by simp)).smul_measure ENNReal.ofReal_ne_top]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [integral_smul_measure, integral_dirac, ENNReal.toReal_ofReal (hw k), smul_eq_mul]

-- The probability of a measurable set is the sum of the weights of the points in it.
private lemma real_atoms (hw : ∀ k, 0 ≤ w k) {S : Set ℝ} (hS : MeasurableSet S) :
    (atoms w x).real S = ∑ k, w k * S.indicator 1 (x k) := by
  rw [measureReal_def, atoms_apply hS, ENNReal.toReal_sum fun k _ => by
    exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top (by
      by_cases h : x k ∈ S <;> simp [Set.indicator, h])]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (hw k)]
  by_cases h : x k ∈ S <;> simp [Set.indicator, h]

-- The identity has a finite second moment.
private lemma memLp_atoms (hw : ∀ k, 0 ≤ w k) (h1 : ∑ k, w k = 1) :
    MemLp id 2 (atoms w x) := by
  have := isProbabilityMeasure_atoms (x := x) hw h1
  refine MemLp.of_bound aestronglyMeasurable_id (∑ k, |x k|) ?_
  rw [atoms, ae_finsetSum_measure_iff]
  intro k _
  refine Measure.ae_smul_measure ?_ _
  rw [ae_dirac_iff (measurableSet_le (by fun_prop) measurable_const)]
  simpa [Real.norm_eq_abs] using Finset.single_le_sum (f := fun k => |x k|)
    (fun k _ => abs_nonneg _) (Finset.mem_univ k)

-- The variance is the weighted sum of the squared deviations from the mean.
private lemma variance_atoms (hw : ∀ k, 0 ≤ w k) (h1 : ∑ k, w k = 1) :
    variance id (atoms w x) = ∑ k, w k * (x k - ∑ j, w j * x j) ^ 2 := by
  have := isProbabilityMeasure_atoms (x := x) hw h1
  rw [variance_eq_integral aemeasurable_id]
  have hmean : ∫ y, y ∂(atoms w x) = ∑ j, w j * x j := integral_atoms hw (fun y => y)
  simp only [id]
  rw [hmean, integral_atoms hw]

/-! ### Markov's inequality -/

/-- **Among the laws on [0, ∞) with mean m ≥ 0, the greatest probability of reaching a > 0 is
min(1, m/a).** For $a > 0$ and $m \ge 0$, the set of the values $\nu([a, \infty))$ over the
probability measures $\nu$ on $\mathbb{R}$ with $\nu((-\infty, 0)) = 0$, an integrable identity and
mean $m$ has the greatest element $\min(1, m/a)$. It is attained by
$(1 - m/a)\delta_0 + (m/a)\delta_a$ when $m \le a$ and by $\delta_m$ when $m > a$; the bound
$m/a$ is Markov's inequality.

Source: derived here; the upper bound is Markov's inequality. -/
theorem markov_isGreatest {a m : ℝ} (ha : 0 < a) (hm : 0 ≤ m) :
    IsGreatest {r : ℝ | ∃ ν : Measure ℝ, IsProbabilityMeasure ν ∧ ν (Set.Iio 0) = 0 ∧
      Integrable id ν ∧ ∫ x, x ∂ν = m ∧ r = ν.real (Set.Ici a)} (min 1 (m / a)) := by
  constructor
  · rcases le_or_gt m a with hma | hma
    · -- the masses `1 - m / a` at `0` and `m / a` at `a`
      have hq : m / a ≤ 1 := (div_le_one ha).2 hma
      have hq0 : 0 ≤ m / a := div_nonneg hm ha.le
      have hw : ∀ k, 0 ≤ (![1 - m / a, m / a] : Fin 2 → ℝ) k := by
        intro k; fin_cases k <;> simp [hq, hq0]
      have h1 : ∑ k, (![1 - m / a, m / a] : Fin 2 → ℝ) k = 1 := by simp
      have := isProbabilityMeasure_atoms (x := ![0, a]) hw h1
      refine ⟨atoms ![1 - m / a, m / a] ![0, a], this, ?_, ?_, ?_, ?_⟩
      · rw [atoms_apply measurableSet_Iio]
        simp [Set.indicator, not_lt.2 ha.le]
      · exact (memLp_atoms hw h1).integrable one_le_two
      · rw [integral_atoms hw]
        simp
        field_simp
      · rw [min_eq_right hq, real_atoms hw measurableSet_Ici]
        simp [Set.indicator, not_le.2 ha]
    · -- the point mass at `m`
      have hw : ∀ k, 0 ≤ (![1] : Fin 1 → ℝ) k := by intro k; fin_cases k; simp
      have h1 : ∑ k, (![1] : Fin 1 → ℝ) k = 1 := by simp
      have := isProbabilityMeasure_atoms (x := ![m]) hw h1
      refine ⟨atoms ![1] ![m], this, ?_, ?_, ?_, ?_⟩
      · rw [atoms_apply measurableSet_Iio]
        simp [Set.indicator, hm]
      · exact (memLp_atoms hw h1).integrable one_le_two
      · rw [integral_atoms hw]
        simp
      · rw [min_eq_left ((one_le_div ha).2 hma.le), real_atoms hw measurableSet_Ici]
        simp [Set.indicator, hma.le]
  · rintro r ⟨ν, hν, h0, hint, hmean, rfl⟩
    refine le_min measureReal_le_one ?_
    have hnn : 0 ≤ᵐ[ν] id := by
      rw [Filter.EventuallyLE, ae_iff]
      simpa [Set.Iio, not_le] using h0
    have h := mul_meas_ge_le_integral_of_nonneg hnn hint a
    simp only [id] at h
    rw [hmean] at h
    rw [le_div_iff₀ ha, mul_comm]
    simpa [Set.Ici] using h

/-! ### Chebyshev's inequality -/

/-- **Among the laws on ℝ with variance exactly σ², σ ≥ 0, the greatest probability of a
deviation c > 0 from the mean is min(1, σ²/c²).** For $\sigma \ge 0$ and $c > 0$, the set of the
values $\nu(\{x : |x - \mathbb{E} X| \ge c\})$ over the probability measures $\nu$ on $\mathbb{R}$
with a finite second moment and variance exactly $\sigma^2$ has the greatest element
$\min(1, \sigma^2/c^2)$. It is attained, when $\sigma \le c$, by the masses $\sigma^2/(2c^2)$ at
$-c$ and at $c$ and $1 - \sigma^2/c^2$ at $0$, and, when $\sigma > c$, by
$\frac12 \delta_{-\sigma} + \frac12 \delta_\sigma$; the bound $\sigma^2/c^2$ is Chebyshev's
inequality.

Source: derived here; the upper bound is Chebyshev's inequality. -/
theorem chebyshev_isGreatest {σ c : ℝ} (hσ : 0 ≤ σ) (hc : 0 < c) :
    IsGreatest {r : ℝ | ∃ ν : Measure ℝ, IsProbabilityMeasure ν ∧ MemLp id 2 ν ∧
      variance id ν = σ ^ 2 ∧ r = ν.real {x | c ≤ |x - ∫ y, y ∂ν|}} (min 1 (σ ^ 2 / c ^ 2)) := by
  constructor
  · rcases le_or_gt σ c with hσc | hσc
    · -- the masses `σ² / (2 c²)` at `± c` and `1 - σ² / c²` at `0`
      set u := σ ^ 2 / c ^ 2 with hu
      have hu0 : 0 ≤ u := by positivity
      have hu1 : u ≤ 1 := (div_le_one (by positivity)).2 (pow_le_pow_left₀ hσ hσc 2)
      have hw : ∀ k, 0 ≤ (![1 - u, u / 2, u / 2] : Fin 3 → ℝ) k := by
        intro k; fin_cases k <;> simp <;> linarith
      have h1 : ∑ k, (![1 - u, u / 2, u / 2] : Fin 3 → ℝ) k = 1 := by
        simp [Fin.sum_univ_three]; ring
      have := isProbabilityMeasure_atoms (x := ![0, -c, c]) hw h1
      have hmean : ∫ y, y ∂(atoms ![1 - u, u / 2, u / 2] ![0, -c, c]) = 0 := by
        rw [integral_atoms hw]; simp [Fin.sum_univ_three]
      refine ⟨_, this, memLp_atoms hw h1, ?_, ?_⟩
      · rw [variance_atoms hw h1]
        simp [Fin.sum_univ_three, hu]
        field_simp
        ring
      · rw [hmean, min_eq_right hu1, real_atoms hw (measurableSet_le measurable_const
          (by fun_prop))]
        simp [Fin.sum_univ_three, Set.indicator, not_le.2 hc, abs_of_pos hc]
    · -- the masses `1/2` at `± σ`
      have hw : ∀ k, 0 ≤ (![1 / 2, 1 / 2] : Fin 2 → ℝ) k := by
        intro k; fin_cases k <;> simp
      have h1 : ∑ k, (![1 / 2, 1 / 2] : Fin 2 → ℝ) k = 1 := by norm_num
      have := isProbabilityMeasure_atoms (x := ![-σ, σ]) hw h1
      have hmean : ∫ y, y ∂(atoms ![1 / 2, 1 / 2] ![-σ, σ]) = 0 := by
        rw [integral_atoms hw]; simp
      have hσ0 : 0 < σ := hc.trans hσc
      refine ⟨_, this, memLp_atoms hw h1, ?_, ?_⟩
      · rw [variance_atoms hw h1]
        simp
        ring
      · rw [hmean, min_eq_left ((one_le_div (by positivity)).2 (pow_le_pow_left₀ hc.le hσc.le 2)),
          real_atoms hw (measurableSet_le measurable_const (by fun_prop))]
        simp [Set.indicator, abs_of_pos hσ0, hσc.le]
        norm_num
  · rintro r ⟨ν, hν, hL, hvar, rfl⟩
    refine le_min measureReal_le_one ?_
    have h := meas_ge_le_variance_div_sq hL hc
    rw [hvar] at h
    have h' := ENNReal.toReal_mono ENNReal.ofReal_ne_top h
    rw [ENNReal.toReal_ofReal (by positivity)] at h'
    simpa [measureReal_def] using h'

/-! ### Cantelli's inequality -/

/-- **Among the laws on ℝ with variance exactly σ², the greatest probability of exceeding the mean
by t > 0 is σ²/(σ² + t²).** For real $\sigma$ and $t > 0$, the set of the values
$\nu(\{x : x - \mathbb{E} X \ge t\})$ over the probability measures $\nu$ on $\mathbb{R}$ with a
finite second moment and variance exactly $\sigma^2$ has the greatest element
$\sigma^2/(\sigma^2 + t^2)$. It is attained by the masses $\sigma^2/(\sigma^2 + t^2)$ at $t$ and
$t^2/(\sigma^2 + t^2)$ at $-\sigma^2/t$; the bound is Cantelli's inequality.

Source: derived here; the upper bound is Cantelli's inequality (F. P. Cantelli, 1928). -/
theorem cantelli_isGreatest {σ t : ℝ} (ht : 0 < t) :
    IsGreatest {r : ℝ | ∃ ν : Measure ℝ, IsProbabilityMeasure ν ∧ MemLp id 2 ν ∧
      variance id ν = σ ^ 2 ∧ r = ν.real {x | t ≤ x - ∫ y, y ∂ν}} (σ ^ 2 / (σ ^ 2 + t ^ 2)) := by
  constructor
  · -- the masses `σ² / (σ² + t²)` at `t` and `t² / (σ² + t²)` at `-σ² / t`
    have hD : 0 < σ ^ 2 + t ^ 2 := by positivity
    set u := σ ^ 2 / (σ ^ 2 + t ^ 2) with hu
    have hu0 : 0 ≤ u := by positivity
    have hu1 : u ≤ 1 := (div_le_one hD).2 (by nlinarith)
    have hw : ∀ k, 0 ≤ (![1 - u, u] : Fin 2 → ℝ) k := by
      intro k; fin_cases k <;> simp <;> linarith
    have h1 : ∑ k, (![1 - u, u] : Fin 2 → ℝ) k = 1 := by simp
    have := isProbabilityMeasure_atoms (x := ![-(σ ^ 2 / t), t]) hw h1
    have hmean : ∫ y, y ∂(atoms ![1 - u, u] ![-(σ ^ 2 / t), t]) = 0 := by
      rw [integral_atoms hw]; simp [hu]; field_simp; ring
    refine ⟨_, this, memLp_atoms hw h1, ?_, ?_⟩
    · rw [variance_atoms hw h1]
      simp [hu]
      field_simp
      ring
    · rw [hmean, real_atoms hw (measurableSet_le measurable_const (by fun_prop))]
      have hneg : ¬ t ≤ -(σ ^ 2 / t) := by
        have : 0 ≤ σ ^ 2 / t := by positivity
        linarith
      simp [Set.indicator, hneg]
  · rintro r ⟨ν, hν, hL, hvar, rfl⟩
    have h := ProbabilityTheory.cantelli hL ht
    rw [hvar] at h
    simpa using h

end MathlibExt.Probability.Concentration.SharpTailBounds
