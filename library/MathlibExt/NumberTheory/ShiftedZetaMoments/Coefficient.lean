/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.NumberTheory.ShiftedZetaMoments.Covariance
public import MathlibExt.NumberTheory.ShiftedZetaMoments.PrimeMajorant

/-!
# Coefficients for the simultaneous shift bound

The weighted sum of the shifted logarithmic polynomials is a single Dirichlet polynomial.
At a cutoff `exp l` with `0 < l ≤ L`, the squared norm of each coefficient in the sum is
bounded by its variance term at `1 + 1/L`. This comparison has coefficient one and holds
for prime powers as well as primes.
-/

@[expose] public section

namespace MathlibExt.NumberTheory.ShiftedZetaMoments

open Complex ArithmeticFunction

variable {m : ℕ} {β : Fin m → ℝ} {l L : ℝ} {n : ℕ}

/-- The coefficient at index `n` obtained by summing the logarithmic polynomials with weights
`β` at shifts `α`. The logarithmic weight is used on `1 ≤ n ≤ exp l`. -/
noncomputable def coeff (β α : Fin m → ℝ) (l : ℝ) (n : ℕ) : ℂ :=
  shiftSum β α n * LSeries.term logCoeff (((1 / 2 + 1 / l : ℝ) : ℂ)) n *
    (((l - Real.log n) / l : ℝ) : ℂ)

/-- The sum of Dirichlet monomials with the shifted coefficients on a finite index set. -/
noncomputable def poly (β α : Fin m → ℝ) (l : ℝ) (S : Finset ℕ) (t : ℝ) : ℂ :=
  ∑ n ∈ S, coeff β α l n * wave n t

/-- Each shifted coefficient is zero off the prime powers by
`ArithmeticFunction.vonMangoldt_eq_zero_iff`. -/
theorem coeff_eq_zero_of_not_prime_pow (β α : Fin m → ℝ) (l : ℝ) (hn : ¬ IsPrimePow n) :
    coeff β α l n = 0 := by
  simp [coeff, LSeries.term, logCoeff, vonMangoldt_eq_zero_iff.mpr hn]

/-- Summing the logarithmic polynomials with real weights gives the Dirichlet polynomial
on all indices between one and `exp l`, for arbitrary real shifts, height and parameter. -/
theorem poly_eq_sum (β α : Fin m → ℝ) (l t : ℝ) :
    poly β α l (Finset.Icc 1 ⌊Real.exp l⌋₊) t =
      ∑ k, (β k : ℂ) * logPoly l (t + α k) := by
  simp only [poly, coeff, shiftSum, logPoly, smoothedSum, term_shift, wave_add,
    Finset.sum_mul, Finset.sum_div, Finset.mul_sum, ofReal_div]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun n _ => ?_
  ring

private lemma coeff_bound (β α : Fin m → ℝ) (hl : 0 < l)
    (hn : n ∈ Finset.Icc 1 ⌊Real.exp l⌋₊) :
    ‖coeff β α l n‖ ≤
      ‖shiftSum β α n‖ * ‖LSeries.term logCoeff (((1 / 2 + 1 / l : ℝ) : ℂ)) n‖ := by
  obtain ⟨hn1, hn'⟩ := Finset.mem_Icc.mp hn
  have hp : 1 ≤ (n : ℝ) := by exact_mod_cast hn1
  have he := (Real.log_le_iff_le_exp (zero_lt_one.trans_le hp)).mpr
    ((Nat.le_floor_iff (Real.exp_pos l).le).mp hn')
  rw [coeff, norm_mul, norm_mul, norm_real, Real.norm_eq_abs,
    abs_of_nonneg (div_nonneg (sub_nonneg.mpr he) hl.le)]
  exact mul_le_of_le_one_right (by positivity)
    ((div_le_one hl).mpr (sub_le_self _ (Real.log_nonneg hp)))

/-- For `0 < l ≤ L` and `1 ≤ n ≤ exp l`, the squared norm of the shifted coefficient is at
most the variance term at `1 + 1/L`, for arbitrary real shifts and weights. -/
theorem norm_coeff_sq_le (β α : Fin m → ℝ) (hl : 0 < l) (hL : l ≤ L)
    (hn : n ∈ Finset.Icc 1 ⌊Real.exp l⌋₊) :
    ‖coeff β α l n‖ ^ 2 ≤ varianceTerm β α (1 + 1 / L) n := by
  refine (pow_le_pow_left₀ (norm_nonneg _) (coeff_bound β α hl hn) 2).trans ?_
  rw [mul_pow, varianceTerm]
  refine mul_le_mul_of_nonneg_left ?_ (sq_nonneg _)
  have hn' : 1 ≤ (n : ℝ) := by exact_mod_cast (Finset.mem_Icc.mp hn).1
  have hp : n ≠ 0 := Nat.ne_of_gt (Finset.mem_Icc.mp hn).1
  rw [LSeries.norm_term_eq, LSeries.norm_term_eq, ite_eq_right hp, ite_eq_right hp,
    ofReal_re, ofReal_re, div_pow, ← Real.rpow_mul_natCast (by positivity)]
  refine div_le_div₀ (norm_nonneg _) (pow_le_of_le_one (norm_nonneg _) (norm_logCoeff_le _)
    (by decide))
    (by positivity) (Real.rpow_le_rpow_of_exponent_le hn' ?_)
  push_cast
  linarith [one_div_le_one_div_of_le hl hL, one_div_pos.mpr hl]

/-- With nonnegative weights and positive `l`, at every index from one to `exp l` the
coefficient norm is at most the sum of the weights divided by `√n`. -/
theorem norm_coeff_le (hβ : ∀ k, 0 ≤ β k) (α : Fin m → ℝ) (hl : 0 < l)
    (hn : n ∈ Finset.Icc 1 ⌊Real.exp l⌋₊) :
    ‖coeff β α l n‖ ≤ (∑ k, β k) / Real.sqrt n := by
  refine (coeff_bound β α hl hn).trans ?_
  rw [div_eq_mul_one_div]
  refine mul_le_mul (norm_shiftSum_le hβ α n) ?_ (norm_nonneg _)
    (Finset.sum_nonneg fun k _ => hβ k)
  have hp : n ≠ 0 := Nat.ne_of_gt (Finset.mem_Icc.mp hn).1
  refine (LSeries.norm_term_le_of_re_le_re logCoeff (s := (((1 / 2 : ℝ) : ℂ)))
    (by rw [ofReal_re, ofReal_re]; linarith [one_div_pos.mpr hl]) n).trans ?_
  rw [LSeries.norm_term_eq, ite_eq_right hp, ofReal_re, Real.sqrt_eq_rpow]
  rw [← one_div]
  exact div_le_div_of_nonneg_right (norm_logCoeff_le n) (by positivity)

end MathlibExt.NumberTheory.ShiftedZetaMoments
