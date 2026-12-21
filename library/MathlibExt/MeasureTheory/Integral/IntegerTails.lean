/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.MeasureTheory.Integral.Lebesgue.Add
public import Mathlib.MeasureTheory.Function.L1Space.Integrable
public import Mathlib.MeasureTheory.Measure.Count
import Mathlib.Algebra.Order.Floor.Semiring
import MathlibExt.Probability.Statistics.WaldInequalities

/-!
# Integer superlevel sets and integrability

Counting the positive integer thresholds reached by a finite height gives its floor.
For a nonnegative measurable function, the sum of the masses of its positive integer
superlevel sets is at most its integral. The integral is at most this sum plus the total mass
of the space. Each threshold includes its endpoint.
On a finite measure space, a nonnegative measurable real function is integrable exactly when the
real masses of its positive integer superlevel sets are summable
(`integrable_nonneg_iff_summable_integer_tails`). On the natural numbers with counting measure,
the constant function $1/2$ is not integrable although all of its positive integer superlevel
sets have measure zero (`count_half_not_integrable_zero_integer_tails`).
-/

public section

open Set MeasureTheory
open scoped ENNReal NNReal

namespace MeasureTheory

variable {X : Type*} [MeasurableSpace X] {μ : Measure X}

-- Apply the existing tail-sum theorem for extended natural numbers to the floor of `f`.
private lemma lintegral_floor_eq_tsum_integer_tails {f : X → ℝ≥0} (hf : Measurable f) :
    (∫⁻ x, (⌊f x⌋₊ : ℝ≥0∞) ∂μ) = ∑' n : ℕ, μ {x | ((n + 1 : ℕ) : ℝ≥0) ≤ f x} := by
  let T (x : X) : ℕ∞ := ⌊f x⌋₊
  have he (n : ℕ) : {x | (n : WithTop ℕ) < T x} = {x | ((n + 1 : ℕ) : ℝ≥0) ≤ f x} := by
    ext x
    exact ENat.natCast_lt_natCast.trans (Nat.succ_le_iff.symm.trans (Nat.le_floor_iff zero_le))
  have h := lintegral_enat_eq_tsum μ (T := T) (fun n ↦ he n ▸ hf measurableSet_Ici)
  simp_rw [he] at h
  exact (lintegral_congr fun x ↦ (ENat.toENNReal_coe ⌊f x⌋₊).symm).trans h

/-- **The integer tail sum bounds the integral to within the total mass.**
For a measure $\mu$ on a measurable space $X$ and a measurable $f:X\to[0,\infty)$, put
$T=\sum_{n=1}^{\infty}\mu\{f\ge n\}$.
Then $T\le\int f\,d\mu\le T+\mu(X)$ as extended nonnegative numbers. The upper bound
accounts for the part of each value left after rounding down.

Source: proved here using the ATLAS tail-sum theorem for extended natural numbers.
See also Richard F. Bass, *Real Analysis for Graduate Students*, version 5.0,
§8.3, Exercise 8.6, p. 75, hint p. 431 (not read; unverified). -/
theorem integer_tail_sum_integral_bounds {f : X → ℝ≥0} (hf : Measurable f) :
    let T := ∑' n : ℕ, μ {x | ((n + 1 : ℕ) : ℝ≥0) ≤ f x}
    T ≤ (∫⁻ x, f x ∂μ) ∧ (∫⁻ x, f x ∂μ) ≤ T + μ univ := by
  dsimp only
  rw [← lintegral_floor_eq_tsum_integer_tails hf]
  constructor
  · apply lintegral_mono
    intro x
    change (⌊f x⌋₊ : ℝ≥0∞) ≤ (f x : ℝ≥0∞)
    exact ENNReal.natCast_le_ofNNReal.mpr (Nat.floor_le (R := ℝ≥0) zero_le)
  · calc
      _ ≤ ∫⁻ x, (⌊f x⌋₊ : ℝ≥0∞) + 1 ∂μ := lintegral_mono fun x ↦ by
        change (f x : ℝ≥0∞) ≤ (⌊f x⌋₊ : ℝ≥0∞) + 1
        simpa only [ENNReal.coe_add, ENNReal.coe_natCast, ENNReal.coe_one] using
          (ENNReal.coe_le_coe.mpr (Nat.lt_floor_add_one (f x)).le)
      _ = _ := by rw [lintegral_add_right _ measurable_const, lintegral_one]

/-- **Integrability on a finite measure space is equivalent to summable integer tails.**
Let $f$ be a nonnegative measurable real function and $\mu$ a finite measure on its domain.
Then $f$ is integrable exactly when the series of real numbers
$\sum_{n=1}^{\infty}\mu\{x:f(x)\ge n\}$ converges. A value equal to the threshold is counted.

Source: proved here.
See also Richard F. Bass, *Real Analysis for Graduate Students*, version 5.0,
§8.3, Exercise 8.6, p. 75, hint p. 431 (not read; unverified). -/
theorem integrable_nonneg_iff_summable_integer_tails [IsFiniteMeasure μ] {f : X → ℝ}
    (hf : Measurable f) (hpos : ∀ x, 0 ≤ f x) :
    Integrable f μ ↔ Summable (fun n : ℕ ↦ μ.real {x | (n : ℝ) + 1 ≤ f x}) := by
  let F (x : X) := (f x).toNNReal
  have hm : Measurable F := hf.real_toNNReal
  have hset (n : ℕ) : {x | ((n + 1 : ℕ) : ℝ≥0) ≤ F x} = {x | (n : ℝ) + 1 ≤ f x} := by
    ext x
    change ((n + 1 : ℕ) : ℝ≥0) ≤ (f x).toNNReal ↔ _
    rw [← NNReal.coe_le_coe, Real.coe_toNNReal _ (hpos x)]
    norm_num
  have hoy (x : X) : ‖f x‖ₑ = (F x : ℝ≥0∞) := by
    rw [Real.eNorm_of_nonneg (hpos x)]; rfl
  have hb := integer_tail_sum_integral_bounds (μ := μ) hm
  simp_rw [hset] at hb
  let a (n : ℕ) := μ {x | (n : ℝ) + 1 ≤ f x}
  have ha (n : ℕ) : a n ≠ ∞ := measure_ne_top _ _
  have hseries : Summable (fun n ↦ (a n).toReal) ↔ (∑' n, a n) ≠ ∞ := by
    have hcoe (n : ℕ) : ((a n).toNNReal : ℝ≥0∞) = a n := ENNReal.coe_toNNReal (ha n)
    simpa only [hcoe, ENNReal.coe_toNNReal_eq_toReal] using
      (ENNReal.tsum_coe_ne_top_iff_summable_coe (f := fun n ↦ (a n).toNNReal)).symm
  change Integrable f μ ↔ Summable (fun n ↦ (a n).toReal)
  rw [hseries]
  constructor
  · intro h
    have hi := h.hasFiniteIntegral
    change (∫⁻ x, ‖f x‖ₑ ∂μ) < ∞ at hi
    simp_rw [hoy] at hi
    exact (hb.1.trans_lt hi).ne
  · intro hs
    refine ⟨hf.aestronglyMeasurable, ?_⟩
    change (∫⁻ x, ‖f x‖ₑ ∂μ) < ∞
    simp_rw [hoy]
    exact hb.2.trans_lt (ENNReal.add_lt_top.mpr ⟨hs.lt_top, measure_lt_top _ _⟩)

/-- **Zero integer tails do not imply integrability for counting measure on the naturals.**
On the natural numbers with counting measure, the constant function with value $1/2$ is not
integrable, although every one of its superlevel sets at a positive integer has measure zero.

Source: proved here.
See also Richard F. Bass, *Real Analysis for Graduate Students*, version 5.0,
§8.3, Exercise 8.6, p. 75 (not read; unverified). -/
theorem count_half_not_integrable_zero_integer_tails :
    ¬Integrable (fun _ : ℕ ↦ (1 / 2 : ℝ)) Measure.count ∧
      ∀ n : ℕ, Measure.count {x : ℕ | (n : ℝ) + 1 ≤ (fun _ ↦ (1 / 2 : ℝ)) x} = 0 := by
  constructor
  · rw [integrable_const_iff_isFiniteMeasure (by norm_num : (1 / 2 : ℝ) ≠ 0), isFiniteMeasure_iff]
    simp [Measure.count_univ]
  · intro n
    have hlt : (1 / 2 : ℝ) < n + 1 := by linarith [Nat.cast_nonneg (α := ℝ) n]
    exact Measure.count_eq_zero_iff.mpr (eq_empty_of_forall_notMem fun _ ↦ hlt.not_ge)

end MeasureTheory
