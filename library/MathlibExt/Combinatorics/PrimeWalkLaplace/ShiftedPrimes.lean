/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Combinatorics.PrimeWalkLaplace.LaplaceProgression
public import Mathlib.MeasureTheory.Group.Circle
public import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Tactic

/-!
# Tests on the circle for shifted primes

For an offset parameter `e`, use the distances `p + e - 1` with prime `p`. The choices
zero and two give the two shifts needed for adjacent starts. We use primes congruent
to `1 - e` so every corresponding power is one on the roots of unity of the given modulus.
-/

open Filter MeasureTheory
open scoped Topology

namespace MathlibExt.Combinatorics.PrimeWalk
noncomputable section

/-- The residue class ensuring that the shifted distance is a multiple of the modulus
for positive indices. -/
@[expose] public def shiftClass (q e : ℕ) : ZMod q := 1 - (e : ZMod q)

/-- The real part of the power at the distance `n + e - 1`, with natural subtraction. -/
@[expose] public def wave (e n : ℕ) (z : Circle) : ℝ := ((z : ℂ) ^ (n + e - 1)).re

/-- The prime weighted sum of the real parts on the class `1 - e` modulo `q`. -/
@[expose] public def response (q e : ℕ) (X : ℝ) (z : Circle) : ℝ :=
  ∑' n, primeMass (shiftClass q e) X n * wave e n z

variable {q e : ℕ} {X : ℝ}

/-- The class for either of the two adjacent shifts is a unit modulo every modulus. -/
public lemma unit_shiftClass (q : ℕ) (he : e = 0 ∨ e = 2) : IsUnit (shiftClass q e) := by
  rcases he with rfl | rfl
  · simp [shiftClass]
  rw [shiftClass, show (1 : ZMod q) - ((2 : ℕ) : ZMod q) = -1 by push_cast; ring]
  exact isUnit_one.neg

/-- Each real power test is continuous on the circle. -/
public lemma continuous_wave (e n : ℕ) : Continuous (wave e n) := by
  unfold wave
  fun_prop

private lemma term_bound (hx : 0 < X) (q e n : ℕ) (z : Circle) :
    ‖primeMass (shiftClass q e) X n * wave e n z‖ ≤ primeMass (shiftClass q e) X n := by
  rw [norm_mul, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (primeMass_nonneg hx ..)]
  exact mul_le_of_le_one_right (primeMass_nonneg hx ..)
    ((Complex.abs_re_le_norm _).trans (by rw [norm_pow, Circle.norm_coe, one_pow]))

/-- At positive scale the response is continuous by uniform convergence. -/
public lemma continuous_response (hx : 0 < X) (q e : ℕ) : Continuous (response q e X) :=
  continuous_tsum (fun n => continuous_const.mul (continuous_wave e n))
    (summable_primeMass hx _) (term_bound hx q e)

/-- For positive scale the absolute value of the response is at most the mass of
its prime class at every point on the circle. -/
public lemma response_le (hx : 0 < X) (q e : ℕ) (z : Circle) :
    |response q e X z| ≤ classMass (shiftClass q e) X := by
  have hs := summable_primeMass hx (shiftClass q e)
  have hf := hs.of_norm_bounded (fun n => term_bound hx q e n z)
  rw [← Real.norm_eq_abs]
  exact (norm_tsum_le_tsum_norm hf.norm).trans (hf.norm.tsum_le_tsum
    (fun n => term_bound hx q e n z) hs)

/-- At any `q`th root of unity on the circle, the response equals the prime class mass. -/
public lemma response_root {z : Circle} (hz : (z : ℂ) ^ q = 1) (e : ℕ) (X : ℝ) :
    response q e X z = classMass (shiftClass q e) X := by
  apply tsum_congr
  intro n
  by_cases h : (n : ZMod q) = shiftClass q e ∧ n.Prime
  · have hd : q ∣ n + e - 1 := by
      rw [← ZMod.natCast_eq_zero_iff, Nat.cast_sub (by have := h.2.pos; omega), Nat.cast_add,
        h.1, shiftClass, Nat.cast_one]
      ring
    obtain ⟨k, hk⟩ := hd
    rw [wave, hk, pow_mul, hz, one_pow, Complex.one_re, mul_one]
  simp [primeMass, h]

private lemma response_twist (hx : 0 < X) (q e : ℕ) (z : Circle) :
    |response q e X z| ≤ ‖primeTwist (shiftClass q e) X z‖ := by
  let u := (z : ℂ) ^ e * (z : ℂ)⁻¹
  have hu : ‖u‖ = 1 := by simp [u]
  have he : response q e X z = (primeTwist (shiftClass q e) X z * u).re := by
    rw [primeTwist, ← tsum_mul_right,
      Complex.re_tsum ((summable_primeTwist hx (Circle.norm_coe z) _).mul_right u)]
    apply tsum_congr
    intro n
    by_cases hn : n.Prime
    · rw [wave, pow_sub₀ _ (Circle.coe_ne_zero z) (by have := hn.pos; omega), pow_add, pow_one]
      simp only [u, mul_assoc, Complex.re_ofReal_mul]
    simp [primeMass, hn]
  rw [he]
  exact (Complex.abs_re_le_norm _).trans (by rw [norm_mul, hu, mul_one])


/-- For a fixed positive modulus and an infinite order point of the circle the sum
of the absolute responses on any fixed number of scales is eventually at most four. -/
public theorem response_bound [NeZero q] (e K : ℕ) {z : Circle}
    (hz : ¬ IsOfFinOrder (z : ℂ)) :
    ∀ᶠ t : ℝ in atTop, ∑ i ∈ Finset.range K, |response q e (scale i t) z| ≤ 4 := by
  filter_upwards [eventually_gt_atTop (0 : ℝ),
    progression_bound (Circle.norm_coe z) hz (shiftClass q e) K] with t ht h
  exact le_trans (Finset.sum_le_sum fun i _ => response_twist (by
    unfold scale; positivity) q e z) h

/-- If every real power test at a shifted prime has integral `c` against a probability
on the circle, the response at positive scale integrates to the prime class mass
multiplied by `c`. -/
public theorem integral_response {μ : Measure Circle} [IsProbabilityMeasure μ] {c : ℝ}
    (h : ∀ p : ℕ, p.Prime → ∫ z, wave e p z ∂μ = c) (hx : 0 < X) (q : ℕ) :
    ∫ z, response q e X z ∂μ = classMass (shiftClass q e) X * c := by
  let f (n : ℕ) (z : Circle) := primeMass (shiftClass q e) X n * wave e n z
  have hi (n : ℕ) : Integrable (f n) μ :=
    (continuous_const.mul (continuous_wave e n)).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have hs : Summable fun n => ∫ z, ‖f n z‖ ∂μ := by
    apply (summable_primeMass hx (shiftClass q e)).of_nonneg_of_le
      (fun n => integral_nonneg fun z => norm_nonneg _)
    intro n
    have he := integral_mono (hi n).norm (integrable_const _)
      (fun z => term_bound hx q e n z)
    simpa using he
  unfold response classMass
  rw [← integral_tsum_of_summable_integral_norm hi hs, ← tsum_mul_right]
  apply tsum_congr
  intro n
  unfold f
  rw [integral_const_mul]
  by_cases hn : n.Prime
  · rw [h n hn]
  simp [primeMass, hn]

end
end MathlibExt.Combinatorics.PrimeWalk
