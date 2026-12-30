/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import Domains.Biology.Neuroscience.FisherSeparability
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Integral.Lebesgue.Basic

/-!
# Tests for Fisher separability of random points in a ball

* On the real line, with threshold $1/2$, the point $1/2$ is not Fisher-separable from $1$, and it
  lies within distance $1$ of $1$.
* The uniform law on the unit ball of $\mathbb R^n$, $n \ge 1$, has density at most $1/V$, so with
  threshold $4/5$ a uniform random point is Fisher-separable from any set of fewer than $(6/5)^n$
  points of the unit ball, except with probability less than $(3/4)^n$.
* Fewer than $(6/5)^n$ independent uniform random points of the unit ball are Fisher-separable with
  threshold $4/5$, except with probability less than $(9/10)^n$.
-/

namespace DomainsTest.Biology.Neuroscience.FisherSeparability

open MeasureTheory Metric Set Domains.Biology.Neuroscience.FisherSeparability
open scoped RealInnerProductSpace ENNReal

/-- On the real line, the point $1/2$ is not Fisher-separable from $1$ with threshold $1/2$, and
it lies in the ball of centre $1$ and radius $1$. -/
theorem half_not_separable_from_one :
    (1 / 2 : ℝ) * ⟪(1 / 2 : ℝ), 1 / 2⟫ < ⟪(1 / 2 : ℝ), 1⟫ ∧
      ‖(1 / 2 : ℝ) - (2 * (1 / 2 : ℝ))⁻¹ • (1 : ℝ)‖ < ‖(1 : ℝ)‖ / (2 * (1 / 2)) := by
  have h : (1 / 2 : ℝ) * ⟪(1 / 2 : ℝ), 1 / 2⟫ < ⟪(1 / 2 : ℝ), 1⟫ := by
    simp only [RCLike.inner_apply, conj_trivial]
    norm_num
  exact ⟨h, (not_fisherSeparable_iff_mem_ball (by norm_num) _ _).1 h⟩

/-- The density of the uniform law on the unit ball of $\mathbb R^n$. -/
noncomputable def uniformDensity (n : ℕ) : EuclideanSpace ℝ (Fin n) → ℝ :=
  (ball (0 : EuclideanSpace ℝ (Fin n)) 1).indicator
    fun _ => (volume.real (ball (0 : EuclideanSpace ℝ (Fin n)) 1))⁻¹

theorem uniformDensity_le (n : ℕ) (x : EuclideanSpace ℝ (Fin n)) :
    uniformDensity n x ≤ 1 / (1 ^ n * volume.real (ball (0 : EuclideanSpace ℝ (Fin n)) 1)) := by
  rw [one_pow, one_mul, one_div]
  unfold uniformDensity
  by_cases hx : x ∈ ball (0 : EuclideanSpace ℝ (Fin n)) 1
  · rw [indicator_of_mem hx]
  · rw [indicator_of_notMem hx]
    exact inv_nonneg.2 (by rw [measureReal_def]; exact ENNReal.toReal_nonneg)

theorem uniformDensity_eq_zero (n : ℕ) (x : EuclideanSpace ℝ (Fin n)) (hx : 1 < ‖x‖) :
    uniformDensity n x = 0 :=
  indicator_of_notMem (by simpa [mem_ball, dist_zero_right] using hx.le) _

/-- A uniform random point of the unit ball is Fisher-separable with threshold $4/5$ from any set
of fewer than $(6/5)^n$ points of the unit ball, except with probability less than $(3/4)^n$. -/
theorem uniformPoint_separable {n : ℕ} (hn : 0 < n) (Y : Finset (EuclideanSpace ℝ (Fin n)))
    (hY : ∀ y ∈ Y, ‖y‖ ≤ 1) (hcard : (Y.card : ℝ) < (6 / 5) ^ n) :
    volume.withDensity (fun x => ENNReal.ofReal (uniformDensity n x))
        {x : EuclideanSpace ℝ (Fin n) | ∃ y ∈ Y, 4 / 5 * ⟪x, x⟫ < ⟪x, y⟫} <
      ENNReal.ofReal ((3 / 4) ^ n) := by
  have h := randomPoint_fisherSeparable hn one_pos one_pos (by norm_num : (0 : ℝ) < 4 / 5)
    (by norm_num : (0 : ℝ) < 6 / 5) Y hY hcard (uniformDensity n) (uniformDensity_le n)
  convert h using 3
  norm_num

/-- The uniform law on the unit ball is a probability measure. -/
theorem isProbabilityMeasure_uniform {n : ℕ} (hn : 0 < n) :
    IsProbabilityMeasure (volume.withDensity
      (fun x : EuclideanSpace ℝ (Fin n) => ENNReal.ofReal (uniformDensity n x))) := by
  have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  constructor
  rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]
  have hfun : (fun x : EuclideanSpace ℝ (Fin n) => ENNReal.ofReal (uniformDensity n x)) =
      (ball (0 : EuclideanSpace ℝ (Fin n)) 1).indicator
        fun _ => ENNReal.ofReal (volume.real (ball (0 : EuclideanSpace ℝ (Fin n)) 1))⁻¹ := by
    funext x
    unfold uniformDensity
    by_cases hx : x ∈ ball (0 : EuclideanSpace ℝ (Fin n)) 1
    · simp [indicator_of_mem hx]
    · simp [indicator_of_notMem hx]
  have hVpos : 0 < volume.real (ball (0 : EuclideanSpace ℝ (Fin n)) 1) := by
    rw [measureReal_def]
    exact ENNReal.toReal_pos (measure_ball_pos volume 0 one_pos).ne' measure_ball_lt_top.ne
  have hV : volume (ball (0 : EuclideanSpace ℝ (Fin n)) 1) =
      ENNReal.ofReal (volume.real (ball (0 : EuclideanSpace ℝ (Fin n)) 1)) := by
    rw [measureReal_def, ENNReal.ofReal_toReal measure_ball_lt_top.ne]
  rw [hfun, lintegral_indicator measurableSet_ball, setLIntegral_const, hV,
    ← ENNReal.ofReal_mul (inv_nonneg.2 hVpos.le), inv_mul_cancel₀ hVpos.ne', ENNReal.ofReal_one]

/-- Fewer than $(6/5)^n$ independent uniform random points of the unit ball of $\mathbb R^n$ are
Fisher-separable with threshold $4/5$, except with probability less than $(9/10)^n$. -/
theorem uniformSet_separable {n : ℕ} (hn : 0 < n) {N : ℕ} (hN : (N : ℝ) < (6 / 5) ^ n) :
    Measure.pi (fun _ : Fin N => volume.withDensity
        (fun x : EuclideanSpace ℝ (Fin n) => ENNReal.ofReal (uniformDensity n x)))
        {ω | ∃ i j, i ≠ j ∧ 4 / 5 * ⟪ω i, ω i⟫ < ⟪ω i, ω j⟫} <
      ENNReal.ofReal ((9 / 10) ^ n) := by
  have := isProbabilityMeasure_uniform hn
  have hind := ProbabilityTheory.iIndepFun_pi (μ := fun _ : Fin N => volume.withDensity
    (fun x : EuclideanSpace ℝ (Fin n) => ENNReal.ofReal (uniformDensity n x)))
    (X := fun _ => id) (fun _ => aemeasurable_id)
  have h := randomSet_fisherSeparable hn one_pos one_pos (by norm_num : (0 : ℝ) < 4 / 5)
    (by norm_num : (0 : ℝ) < 6 / 5) hN (fun i (ω : Fin N → EuclideanSpace ℝ (Fin n)) => ω i)
    (fun i => measurable_pi_apply i) hind
    (fun _ => uniformDensity n) (fun _ => uniformDensity_le n)
    (fun _ => uniformDensity_eq_zero n) (fun i => (measurePreserving_eval _ i).map_eq)
  convert h using 3
  norm_num

end DomainsTest.Biology.Neuroscience.FisherSeparability
