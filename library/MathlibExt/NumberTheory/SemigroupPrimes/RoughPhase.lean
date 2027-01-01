/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.NumberTheory.SemigroupPrimes.PhaseAverage

/-!
# Character sums over rough numbers

For a primitive additive character modulo positive `q` and logarithmic cutoff
`r ≥ 2`, compare the upper polynomial with the roughness indicator twice.
Over a full common period the comparison bounds the main coefficient.
On `(0,N]` only the polynomial and its corrections incur rounding errors,
so the size of the common period does not enter the final bound.
-/

@[expose] public noncomputable section

namespace MetaMathlibExt.SemigroupPrimes

open Finset Real

variable {q : ℕ} [NeZero q] {r : ℝ} {ψ : AddChar (ZMod q) ℂ}

private theorem rough_approx (hψ : ψ.IsPrimitive) (hr : 0 ≤ r) (K N : ℕ) :
    ‖(∑ n ∈ sifted r N, ψ n) - ↑((N : ℝ) * mainTerm r K q none)‖ ≤
      N * remainder (blocks r) K recip +
        exp (4 * (K + 1 : ℝ) * r) * (depth r * rounding r 1 N + rounding r q N) := by
  let U := upper (blocks r) K
  let s := ∑ n ∈ Ioc 0 N, (U (hit n) : ℂ) * ψ n
  have hu : ‖(∑ n ∈ sifted r N, ψ n) - s‖ ≤
      ∑ n ∈ Ioc 0 N, remainder (blocks r) K (hit n) := by
    unfold sifted s U
    rw [norm_sub_rev, sum_filter, ← sum_sub_distrib]
    refine norm_sum_le_of_le _ fun n hn => ?_
    have he : (if n.IsRough ⌊exp r⌋₊ then ψ n else 0) =
        (↑(if n.IsRough ⌊exp r⌋₊ then (1 : ℝ) else 0) : ℂ) * ψ n := by split <;> simp
    rw [he, ← sub_mul, ← Complex.ofReal_sub, norm_mul, AddChar.norm_apply, mul_one,
      Complex.norm_real, Real.norm_eq_abs]
    exact upper_gap hr K (mem_Ioc.mp hn).1
  rw [← dist_eq_norm]
  refine (dist_triangle _ s _).trans ?_
  rw [dist_eq_norm, dist_eq_norm]
  refine ((add_le_add (hu.trans (remainder_average hr K N))
    (phase_block hψ hr K N none)).trans_eq ?_)
  ring

private theorem mainTerm_bound (hψ : ψ.IsPrimitive) (hr : 0 ≤ r) (K : ℕ) :
    |mainTerm r K q none| ≤
      remainder (blocks r) K recip + density (primes r) recip * penalty q := by
  let N := primeProduct r * q
  have hp : 0 < primeProduct r := prod_pos fun _ h => (mem_primes.mp h).2.pos
  have hN : (0 : ℝ) < N := by exact_mod_cast Nat.mul_pos hp (NeZero.pos q)
  have hc : complete r q N := dvd_rfl
  have hc' : complete r 1 N := by
    rw [complete, mul_one]
    exact dvd_mul_right _ _
  have ha := rough_approx hψ hr K N
  rw [full_period hψ hc, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs,
    ← mul_sub, abs_mul, abs_of_pos hN] at ha
  simp only [rounding, hc, hc', ↓reduceIte, mul_zero, add_zero] at ha
  have he := (le_of_mul_le_mul_left ha hN)
  rw [abs_sub_comm] at he
  have hb := (abs_sub_abs_le_abs_sub _ _).trans he
  linarith only [hb, full_coefficient_bound r (NeZero.ne q)]

/-- At logarithmic cutoff `r ≥ 2`, the sum of a primitive additive character
modulo any positive `q` over the positive integers up to `N` with no prime
factor at most `exp r` satisfies this bound at each truncation index `K`.
The coefficient of `(1/4)^K` in the main term is independent of `K` and `q`. -/
theorem rough_phase (hψ : ψ.IsPrimitive) (hr : 2 ≤ r) (K N : ℕ) :
    ‖∑ n ∈ sifted r N, ψ n‖ ≤
      N * ((2 * loss massConstant * (1 / 4) ^ K + penalty q) * (exp massConstant / r)) +
        exp (4 * (K + 1 : ℝ) * r) * (depth r + (q : ℝ)) := by
  have hr' : 0 ≤ r := by linarith
  have ha := rough_approx hψ hr' K N
  have he := norm_le_norm_sub_add (∑ n ∈ sifted r N, ψ n)
    (↑((N : ℝ) * mainTerm r K q none) : ℂ)
  rw [Complex.norm_real, Real.norm_eq_abs, abs_mul, abs_of_nonneg (Nat.cast_nonneg _)] at he
  have hb := mul_le_mul_of_nonneg_left (mainTerm_bound hψ hr' K) (Nat.cast_nonneg (α := ℝ) N)
  refine he.trans ((add_le_add ha hb).trans ?_)
  have hc := mul_le_mul_of_nonneg_left (remainder_model hr' K) (Nat.cast_nonneg (α := ℝ) N)
  have hq := penalty_nonneg q
  have hl : 0 ≤ loss massConstant := by unfold loss majorant; positivity
  have hd := mul_le_mul_of_nonneg_left (density_primes r hr)
    (show 0 ≤ (N : ℝ) * (2 * loss massConstant * (1 / 4) ^ K + penalty q) by positivity)
  have hs : depth r * rounding r 1 N + rounding r q N ≤ depth r + (q : ℝ) := by
    have h1 := rounding_le r 1 N
    rw [Nat.cast_one] at h1
    exact add_le_add (mul_le_of_le_one_right (by positivity) h1) (rounding_le r q N)
  linarith only [hc, hd, mul_le_mul_of_nonneg_left hs (exp_pos (4 * (K + 1 : ℝ) * r)).le]

end MetaMathlibExt.SemigroupPrimes
