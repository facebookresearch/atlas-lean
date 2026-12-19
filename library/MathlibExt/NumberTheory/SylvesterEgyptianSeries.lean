/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.NumberTheory.Recurrences.SylvesterSequence
public import Mathlib.Topology.Algebra.InfiniteSum.ENNReal
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# The Egyptian expansion of one from Sylvester's sequence

The defining recurrence makes $s_{n+1}-1=s_n(s_n-1)$. With the remainders $r_n=1/(s_n-1)$ this
gives $1/s_n=r_n-r_{n+1}$, so the sum of the reciprocals telescopes, and the remainders $r_n$
tend to zero.

## References

* K. Soundararajan, *Approximating 1 from below using n Egyptian fractions*, p. 1, definition
  and observation after (1), [arXiv:math/0502247v1](https://arxiv.org/abs/math/0502247v1).
-/

namespace MathlibExt.NumberTheory

open Finset Filter Recurrences.SylvesterSequenceWanted
open scoped Topology

private lemma step (n : ℕ) :
    sylvesterNumber (n + 1) = sylvesterNumber n * (sylvesterNumber n - 1) + 1 := by
  rw [show sylvesterNumber (n + 1) = sylvesterNumber n ^ 2 - sylvesterNumber n + 1 from
    Nat.generalizedSylvester_succ 1 n, Nat.mul_sub, pow_two, mul_one]

private lemma growth (n : ℕ) : n + 2 ≤ sylvesterNumber n := by
  induction n with
  | zero => decide
  | succ n ih =>
    rw [step]
    have hx : 1 ≤ sylvesterNumber n - 1 := by omega
    nlinarith [Nat.mul_le_mul_left (sylvesterNumber n) hx]

/-- **Sylvester prefix product.** With $s_0=2$, the product of the first $n$ terms of the
Sylvester sequence is $s_n-1$ for all $n\ge0$.

Source: K. Soundararajan, *Approximating 1 from below using n Egyptian fractions*, p. 1,
opening definition (one-based indices), [arXiv:math/0502247v1](https://arxiv.org/abs/math/0502247v1). -/
public theorem prod_range_sylvesterNumber (n : ℕ) :
    ∏ i ∈ range n, sylvesterNumber i = sylvesterNumber n - 1 := by
  induction n with
  | zero => rfl
  | succ n ih => rw [prod_range_succ, ih, step, Nat.add_sub_cancel, Nat.mul_comm]

/-- **Remainder after a Sylvester prefix.** Let $s_0=2,s_1=3,\ldots$ be the Sylvester numbers.
For every nonnegative integer $n$, the sum of the reciprocals of the first $n$ terms plus
$1/(s_n-1)$ equals one. At $n=0$ the sum is empty.

Source: K. Soundararajan, *Approximating 1 from below using n Egyptian fractions*,
[arXiv:math/0502247v1](https://arxiv.org/abs/math/0502247v1), p. 1, observation after (1). -/
public theorem sum_range_inv_sylvesterNumber (n : ℕ) :
    (∑ i ∈ range n, (1 : ℚ) / sylvesterNumber i) + 1 / (sylvesterNumber n - 1 : ℚ) = 1 := by
  induction n with
  | zero => norm_num [sylvesterNumber]
  | succ n ih =>
    rw [sum_range_succ, step]
    have h1 : 1 ≤ sylvesterNumber n := by have := growth n; omega
    have hx : (1 : ℚ) < sylvesterNumber n := by exact_mod_cast (show 1 < sylvesterNumber n by
      have := growth n; omega)
    push_cast [Nat.cast_sub h1]
    rw [add_sub_cancel_right, add_assoc]
    convert ih using 2
    field_simp
    ring

/-- **Sylvester's reciprocal series.** The series of the reciprocals of the Sylvester numbers
converges to one.

Source: K. Soundararajan, *Approximating 1 from below using n Egyptian fractions*,
[arXiv:math/0502247v1](https://arxiv.org/abs/math/0502247v1), p. 1, observation after (1).
This passage states the finite identity, not the infinite sum. -/
public theorem hasSum_inv_sylvesterNumber : HasSum (fun i ↦ (1 : ℝ) / sylvesterNumber i) 1 := by
  apply (hasSum_iff_tendsto_nat_of_nonneg (fun _ ↦ by positivity) _).mpr
  have hg : Tendsto (fun n : ℕ ↦ (sylvesterNumber n : ℝ) - 1) atTop atTop := by
    apply tendsto_atTop_mono (f := fun n : ℕ ↦ (n : ℝ)) _ tendsto_natCast_atTop_atTop
    intro n
    have h : (n : ℝ) + 2 ≤ sylvesterNumber n := by exact_mod_cast growth n
    linarith
  have hlim := tendsto_const_nhds (x := (1 : ℝ)) |>.sub (tendsto_inv_atTop_zero.comp hg)
  simp only [sub_zero] at hlim
  apply hlim.congr
  intro n
  have h : (∑ i ∈ range n, (1 : ℝ) / sylvesterNumber i) + 1 / (sylvesterNumber n - 1 : ℝ) = 1 := by
    simpa only [Rat.cast_add, Rat.cast_one, Rat.cast_sum, Rat.cast_div, Rat.cast_natCast,
      Rat.cast_sub] using congrArg (fun r : ℚ ↦ (r : ℝ)) (sum_range_inv_sylvesterNumber n)
  change 1 - ((sylvesterNumber n : ℝ) - 1)⁻¹ = _
  rw [← one_div]; linarith

end MathlibExt.NumberTheory
