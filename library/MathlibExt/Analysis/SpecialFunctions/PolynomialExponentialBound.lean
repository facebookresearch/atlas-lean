/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0

Modified for Atlas: exposed the source's explicit constant as a bound for nonnegative
real inputs and retained the natural-input, base-two exponential estimate.
-/
module

public import Mathlib.Algebra.Polynomial.Eval.Defs
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecificLimits.Normed

/-! # Uniform polynomial bounds by exponentials

For a positive exponential rate, a fixed power is bounded by an explicit natural multiple
of the exponential on the entire nonnegative half-line.

Adapted from `eth/proof/machines/StepMachines/Math/SatArith.lean` in
https://github.com/anthropics/formal-math/tree/16a5ce41304fcdaea4e0be7c132e1c361dc26da5.
The source uses natural inputs and base two; the first theorem separately generalizes the
input to a nonnegative real and exposes the constant used in its proof.

Attribution notice:
eth: a Lean 4 formalization of "A 2^o(n) Time Algorithm for 3-SAT"
Copyright 2026 Anthropic, PBC
Licensed under Apache 2.0 (see LICENSE).
-/

@[expose] public section

namespace Real

/-- An explicit natural multiple of a positive-rate exponential bounds a fixed power. -/
theorem pow_le_natCeil_mul_exp (n : ℕ) {c x : ℝ} (hc : 0 < c) (hx : 0 ≤ x) :
    x ^ n ≤ (⌈(n.factorial : ℝ) / c ^ n⌉₊ : ℝ) * exp (c * x) := by
  have h := pow_div_factorial_le_exp (x := c * x) (by positivity) n
  have hf : (0 : ℝ) < n.factorial := by exact_mod_cast n.factorial_pos
  have heq : x ^ n = (n.factorial / c ^ n) * ((c * x) ^ n / n.factorial) := by
    rw [mul_pow]
    field_simp
  rw [heq]
  exact mul_le_mul (Nat.le_ceil _) h (by positivity) (by positivity)

/-- A single natural constant bounds a fixed power by a positive-rate exponential. -/
theorem exists_nat_pow_le_mul_exp (n : ℕ) {c : ℝ} (hc : 0 < c) :
    ∃ C : ℕ, ∀ x : ℝ, 0 ≤ x → x ^ n ≤ C * exp (c * x) :=
  ⟨⌈(n.factorial : ℝ) / c ^ n⌉₊, fun _ hx => pow_le_natCeil_mul_exp n hc hx⟩

/-- The source estimate: a natural-input polynomial is bounded by a base-two exponential. -/
theorem exists_nat_pow_le_mul_two_rpow (n : ℕ) {c : ℝ} (hc : 0 < c) :
    ∃ C : ℕ, ∀ x : ℕ, (x : ℝ) ^ n ≤ C * (2 : ℝ) ^ (c * x) := by
  have hk : 0 < c * log 2 := mul_pos hc (log_pos one_lt_two)
  obtain ⟨C, hC⟩ := exists_nat_pow_le_mul_exp n hk
  refine ⟨C, fun x => ?_⟩
  calc
    (x : ℝ) ^ n ≤ C * exp ((c * log 2) * x) := hC _ (Nat.cast_nonneg _)
    _ = C * (2 : ℝ) ^ (c * x) := by
      congr 1
      rw [rpow_def_of_pos two_pos]
      congr 1
      ring

end Real

namespace Polynomial

open Filter Asymptotics

/-- On natural inputs, a polynomial with natural coefficients is little-o of `r ^ n`
for every real base `r > 1`. -/
theorem isLittleO_eval_natCast_const_pow (p : Polynomial ℕ) {r : ℝ} (hr : 1 < r) :
    (fun n : ℕ => ((p.eval n : ℕ) : ℝ)) =o[atTop] (fun n : ℕ => r ^ n) := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq => simpa only [eval_add, Nat.cast_add] using hp.add hq
  | monomial k c =>
    simpa only [eval_monomial, Nat.cast_mul, Nat.cast_pow] using
      (isLittleO_pow_const_const_pow_of_one_lt (R := ℝ) k hr).const_mul_left (c : ℝ)

/-- A polynomial with natural coefficients is eventually less than `b ^ n` for any
natural base `b > 1`. -/
theorem eventually_eval_lt_pow_of_one_lt (p : Polynomial ℕ) {b : ℕ} (hb : 1 < b) :
    ∀ᶠ n : ℕ in atTop, p.eval n < b ^ n := by
  have hb' : (1 : ℝ) < b := by exact_mod_cast hb
  have h := (p.isLittleO_eval_natCast_const_pow hb').eventuallyLT_norm_of_eventually_pos
    (Eventually.of_forall fun n => norm_pos_iff.mpr (pow_ne_zero n (zero_lt_one.trans hb').ne'))
  filter_upwards [h] with n hn
  simpa only [Real.norm_natCast, Real.norm_of_nonneg (pow_nonneg (Nat.cast_nonneg b) n),
    ← Nat.cast_pow, Nat.cast_lt] using hn

end Polynomial
