/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Data.PNat.Defs
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Sine coefficients of a parabolic deflection of a hinged unit beam

We compute the signed amplitude of each sine mode for the initial shape `x(x - 1)/10`.

## i. Overview

On the unit interval the squared norm of each positive sine mode is `1/2`, so the
coefficient is twice the integral against that mode. We first allow any nonzero real
frequency `k`. Two integrations by parts give a primitive whose endpoint difference
contains both `sin k` and `cos k`. Setting `k = nπ` makes the sine term vanish, and the
cosine term selects just the odd modes. This calculation concerns the coefficients
alone. It does not require a convergence theorem for the series or a beam evolution.

## ii. Key results

* `BeamModes.integral_parabolicDeflection_mul_sin` evaluates the integral for real `k ≠ 0`.
* `BeamModes.sineCoeff_parabolicDeflection` gives the coefficients for every positive mode.

## iii. Table of contents

* A. The integral at a real frequency
* B. The sine coefficients

## iv. References

* [Jiří Lebl, *Notes on Diffy Qs: Differential Equations for Engineers*, 6th ed., v6.12
  (§5.2, Example 5.2.1, p. 284; §4.4.2, Theorem 4.4.1, p. 220;
  §4.6, Example 4.6.1, p. 236)][lebl2026diffyqs612].
  The beam example gives the odd modes. The theorem fixes the normalization.
  The heat example uses `50x(1 - x)`, which gives the beam profile after scaling by `-1/500`.
-/

namespace BeamModes

/-! ## A. The integral at a real frequency -/

/-- Twice the integral of the parabolic beam profile against a sine of any nonzero real
frequency. We derive this formula here, including the boundary term for `sin k ≠ 0`. -/
public lemma integral_parabolicDeflection_mul_sin {k : ℝ} (hk : k ≠ 0) :
    2 * (∫ x in (0 : ℝ)..1, x * (x - 1) / 10 * Real.sin (k * x)) =
      (k * Real.sin k + 2 * (Real.cos k - 1)) / (5 * k ^ 3) := by
  -- Clear the denominators in the primitive from two integrations by parts.
  let F (x : ℝ) := -(k ^ 2) * (x * (x - 1)) * Real.cos (k * x) +
    k * (2 * x - 1) * Real.sin (k * x) + 2 * Real.cos (k * x)
  have hF (x : ℝ) :
      HasDerivAt F (10 * k ^ 3 * (x * (x - 1) / 10 * Real.sin (k * x))) x := by
    have hx := hasDerivAt_id' x
    have hkx := hasDerivAt_const_mul (x := x) k
    have hp := (hx.mul (hx.sub_const 1)).const_mul (-(k ^ 2))
    have hq := ((hx.const_mul 2).sub_const 1).const_mul k
    apply (((hp.mul hkx.cos).add (hq.mul hkx.sin)).add (hkx.cos.const_mul 2)).congr_deriv
    simp only [Pi.mul_apply]
    ring
  have hcont : Continuous (fun x : ℝ => 10 * k ^ 3 * (x * (x - 1) / 10 * Real.sin (k * x))) :=
    by fun_prop
  rw [eq_div_iff (mul_ne_zero (by norm_num) (pow_ne_zero 3 hk))]
  calc
    _ = ∫ x in (0 : ℝ)..1, 10 * k ^ 3 * (x * (x - 1) / 10 * Real.sin (k * x)) := by
      rw [intervalIntegral.integral_const_mul]
      ring
    _ = F 1 - F 0 := intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun x _ => hF x) (hcont.intervalIntegrable _ _)
    _ = _ := by
      simp [F]
      ring

/-! ## B. The sine coefficients -/

/-- For each positive integer $n$, the coefficient of $\sin(n\pi x)$ for the deflection
$f(x) = x(x-1)/10$ on $[0,1]$, normalised as twice the integral of $f(x)\sin(n\pi x)$
over that interval, is zero for even $n$ and $-4/(5\pi^3 n^3)$ for odd $n$.

Source: [Jiří Lebl, *Notes on Diffy Qs: Differential Equations for Engineers*, 6th ed., v6.12
(§5.2, Example 5.2.1, p. 284; §4.4.2, Theorem 4.4.1, p. 220;
§4.6, Example 4.6.1, p. 236)][lebl2026diffyqs612]. -/
public theorem sineCoeff_parabolicDeflection (n : ℕ+) :
    2 * (∫ x in (0 : ℝ)..1, x * (x - 1) / 10 * Real.sin ((n : ℝ) * Real.pi * x)) =
      if Even (n : ℕ) then 0 else -4 / (5 * Real.pi ^ 3 * (n : ℝ) ^ 3) := by
  have hn : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr n.ne_zero
  rw [integral_parabolicDeflection_mul_sin (mul_ne_zero hn Real.pi_ne_zero),
    Real.sin_nat_mul_pi, Real.cos_nat_mul_pi]
  split
  · rename_i h
    simp [h.neg_one_pow]
  · rename_i h
    rw [(Nat.not_even_iff_odd.mp h).neg_one_pow]
    ring

end BeamModes
