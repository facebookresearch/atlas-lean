/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Sine coefficients of a string plucked at its midpoint

A length-two string raised to height `1/10` at its center has alternating odd-mode amplitudes.

## i. Overview

The initial shape is linear on each side of the midpoint and vanishes at the fixed ends.
For this length the sine coefficient normalization `2/L` is one. We split the oriented
integral at the midpoint, where the two linear profiles agree. Integration by parts on
each half leaves opposite cosine terms there. For a positive integer mode `n`, the
remaining term from the right endpoint vanishes because `sin(nπ) = 0`.

The result computes the displacement coefficients alone. It requires no differentiability
of the profile at the midpoint and no convergence assumption on the displacement series.

## ii. Key results

- `integral_midpointPluck_mul_sin` evaluates the two half-interval integrals together
  for every nonzero real frequency.
- `midpointPluck_sineCoefficients` computes every positive mode and gives both parities.

## iii. Table of contents

- A. Normalization and the two halves
- B. Integration by parts at a real frequency
- C. Integer modes and parity

## iv. References

- [Jiří Lebl, *Notes on Diffy Qs: Differential Equations for Engineers*, 6th ed., v6.12
  (§4.4.2, Theorem 4.4.1, p. 220, and §4.7, Theorem 4.7.1, Example 4.7.1 and
  Figure 4.21, pp. 245–247)][lebl2026diffyqs612].
- Mathlib, `intervalIntegral.integral_mul_deriv_eq_deriv_mul`, for integration by parts.
-/

namespace PhyslibExt.ClassicalMechanics.WaveEquation

open Real

noncomputable section

/-! ## A. Normalization and the two halves -/

/-- The sine coefficient at index `n` for the string of length `2` with initial
displacement `min x (2 - x) / 10` on `[0, 2]`. The factor `2/2` is the normalization
`2/L` and the frequency is `nπ/2`. Index zero gives the integral against the zero function.

Source: [Jiří Lebl, *Notes on Diffy Qs: Differential Equations for Engineers*, 6th ed., v6.12
(§4.4.2, Theorem 4.4.1, p. 220, and §4.7, Example 4.7.1, pp. 246–247)][lebl2026diffyqs612]. -/
@[expose] public def midpointPluckCoeff (n : ℕ) : ℝ :=
  (2 / 2 : ℝ) * ∫ x in (0 : ℝ)..2, min x (2 - x) / 10 * sin ((n : ℝ) * π / 2 * x)

private lemma midpointPluckCoeff_eq_integrals (n : ℕ) :
    midpointPluckCoeff n =
      (∫ x in (0 : ℝ)..1, x / 10 * sin ((n : ℝ) * π / 2 * x)) +
      (∫ x in (1 : ℝ)..2, (2 - x) / 10 * sin ((n : ℝ) * π / 2 * x)) := by
  let f (x : ℝ) := min x (2 - x) / 10 * sin ((n : ℝ) * π / 2 * x)
  have hc : Continuous f := by
    unfold f
    fun_prop
  change (2 / 2 : ℝ) * (∫ x in (0 : ℝ)..2, f x) = _
  rw [div_self two_ne_zero, one_mul, ← intervalIntegral.integral_add_adjacent_intervals
    (hc.intervalIntegrable 0 1) (hc.intervalIntegrable 1 2)]
  congr 1
  · apply intervalIntegral.integral_congr
    intro x hx
    rw [Set.uIcc_of_le zero_le_one] at hx
    unfold f
    rw [min_eq_left (show x ≤ 2 - x by linarith only [hx.2])]
  · apply intervalIntegral.integral_congr
    intro x hx
    rw [Set.uIcc_of_le (by norm_num : (1 : ℝ) ≤ 2)] at hx
    unfold f
    rw [min_eq_right (show 2 - x ≤ x by linarith only [hx.1])]

/-! ## B. Integration by parts at a real frequency -/

private lemma sine_integral_of_constant_derivative {f : ℝ → ℝ} {m : ℝ}
    (hf : ∀ x, HasDerivAt f m x) (k a b : ℝ) :
    k ^ 2 * (∫ x in a..b, f x * sin (k * x)) =
      (m * sin (k * b) - k * f b * cos (k * b)) -
      (m * sin (k * a) - k * f a * cos (k * a)) := by
  -- Use -k cos(kx) to avoid dividing by k during integration by parts.
  have hv (x : ℝ) :
      HasDerivAt (fun t => -k * cos (k * t)) (k ^ 2 * sin (k * x)) x :=
    ((hasDerivAt_const_mul (x := x) k).cos.const_mul (-k)).congr_deriv (by ring)
  have hc : Continuous (fun x => k ^ 2 * sin (k * x)) := by fun_prop
  have hi : (∫ x in a..b, m * (-k * cos (k * x))) = -m * sin (k * b) - -m * sin (k * a) := by
    apply intervalIntegral.integral_eq_sub_of_hasDerivAt (f := fun t => -m * sin (k * t))
    · intro x _
      exact ((hasDerivAt_const_mul (x := x) k).sin.const_mul (-m)).congr_deriv (by ring)
    · exact (show Continuous (fun x => m * (-k * cos (k * x))) by fun_prop).intervalIntegrable _ _
  calc
    _ = ∫ x in a..b, f x * (k ^ 2 * sin (k * x)) := by
      rw [← intervalIntegral.integral_const_mul]
      exact intervalIntegral.integral_congr fun _ _ => mul_left_comm _ _ _
    _ = f b * (-k * cos (k * b)) - f a * (-k * cos (k * a)) -
        ∫ x in a..b, m * (-k * cos (k * x)) :=
      intervalIntegral.integral_mul_deriv_eq_deriv_mul
        (u' := fun _ => m) (v := fun x => -k * cos (k * x))
        (v' := fun x => k ^ 2 * sin (k * x)) (fun x _ => hf x) (fun x _ => hv x)
        (continuous_const.intervalIntegrable _ _) (hc.intervalIntegrable _ _)
    _ = _ := by
      rw [hi]
      ring

/-- For every nonzero real frequency `k`, the oriented integrals of `x/10 * sin(kx)`
from `0` to `1` and of `(2 - x)/10 * sin(kx)` from `1` to `2` sum to
`(2 sin k - sin(2k))/(10 k²)`. We derive this real-frequency formula here. -/
public lemma integral_midpointPluck_mul_sin {k : ℝ} (hk : k ≠ 0) :
    (∫ x in (0 : ℝ)..1, x / 10 * sin (k * x)) +
      (∫ x in (1 : ℝ)..2, (2 - x) / 10 * sin (k * x)) =
        (2 * sin k - sin (2 * k)) / (10 * k ^ 2) := by
  have h₁ := sine_integral_of_constant_derivative
    (fun x : ℝ => (hasDerivAt_id' x).div_const 10) k 0 1
  have h₂ := sine_integral_of_constant_derivative
    (fun x : ℝ => ((hasDerivAt_id' x).const_sub 2).div_const 10) k 1 2
  simp only [mul_one, mul_zero, sin_zero, cos_zero] at h₁ h₂
  rw [eq_div_iff (by positivity), mul_comm 2 k]
  linarith only [h₁, h₂]

/-! ## C. Integer modes and parity -/

/-- For every positive integer `n`, the sine coefficient of `min(x, 2 - x)/10` on `[0, 2]`
with normalization `2/2` is the sum of the integrals against `sin(nπx/2)` on `[0, 1]` and
`[1, 2]`. It equals `4 sin(nπ/2)/(5 n² π²)`. For each positive integer `j`, the coefficient
at `2j` is zero and the coefficient at `2j - 1` is `4 (-1)^(j+1)/(5 (2j - 1)² π²)`.
Lebl gives the series in Example 4.7.1. We evaluate the integrals here.

Source: [Jiří Lebl, *Notes on Diffy Qs: Differential Equations for Engineers*, 6th ed., v6.12
(§4.4.2, Theorem 4.4.1, p. 220, and §4.7, Theorem 4.7.1, Example 4.7.1 and
Figure 4.21, pp. 246–247)][lebl2026diffyqs612]. -/
public lemma midpointPluck_sineCoefficients :
    (∀ n : ℕ, 0 < n →
      midpointPluckCoeff n =
        (∫ x in (0 : ℝ)..1, x / 10 * sin ((n : ℝ) * π / 2 * x)) +
        (∫ x in (1 : ℝ)..2, (2 - x) / 10 * sin ((n : ℝ) * π / 2 * x)) ∧
      midpointPluckCoeff n = 4 / (5 * (n : ℝ) ^ 2 * π ^ 2) * sin ((n : ℝ) * π / 2)) ∧
    (∀ j : ℕ, 1 ≤ j →
      midpointPluckCoeff (2 * j) = 0 ∧
      midpointPluckCoeff (2 * j - 1) =
        4 * (-1 : ℝ) ^ (j + 1) / (5 * (2 * (j : ℝ) - 1) ^ 2 * π ^ 2)) := by
  have h (n : ℕ) (hn : 0 < n) :
      midpointPluckCoeff n = 4 / (5 * (n : ℝ) ^ 2 * π ^ 2) * sin ((n : ℝ) * π / 2) := by
    have hk : (n : ℝ) * π / 2 ≠ 0 := by positivity
    rw [midpointPluckCoeff_eq_integrals, integral_midpointPluck_mul_sin hk,
      show 2 * ((n : ℝ) * π / 2) = (n : ℝ) * π by ring, sin_nat_mul_pi]
    ring
  refine ⟨fun n hn => ⟨midpointPluckCoeff_eq_integrals n, h n hn⟩, ?_⟩
  intro j hj
  constructor
  · rw [h (2 * j) (by omega)]
    push_cast
    rw [show 2 * (j : ℝ) * π / 2 = (j : ℝ) * π by ring, sin_nat_mul_pi, mul_zero]
  · rw [h (2 * j - 1) (by omega), Nat.cast_sub (by omega : 1 ≤ 2 * j)]
    push_cast
    rw [show (2 * (j : ℝ) - 1) * π / 2 = (j : ℝ) * π - π / 2 by ring,
      sin_sub_pi_div_two, cos_nat_mul_pi, pow_succ (-1 : ℝ) j]
    ring

end

end PhyslibExt.ClassicalMechanics.WaveEquation
