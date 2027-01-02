/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.NumberTheory.ShiftedZetaMoments.LogSeries
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-!
# Phases of Dirichlet monomials

The phase at index `n` and height `t` is `exp(-i t log n)`, with value one at index zero.
For real weights, the squared norm of the sum of shifted phases expands into a double sum
depending only on the pairwise differences of the shifts.
-/

@[expose] public section

namespace MathlibExt.NumberTheory.ShiftedZetaMoments

open Complex ArithmeticFunction
open scoped ComplexConjugate

/-- The unit complex number `exp(-i t log n)`. At `n = 0` the convention `log 0 = 0` gives one. -/
noncomputable def wave (n : ℕ) (t : ℝ) : ℂ := exp (-((Real.log n : ℝ) : ℂ) * (t * I))

/-- Each Dirichlet phase has norm one, by `Complex.norm_exp`. -/
@[simp] theorem norm_wave (n : ℕ) (t : ℝ) : ‖wave n t‖ = 1 := by
  unfold wave
  generalize Real.log n = r
  simp [norm_exp]

/-- Phases at the same index multiply when the heights add, by `Complex.exp_add`. -/
theorem wave_add (n : ℕ) (t u : ℝ) : wave n (t + u) = wave n t * wave n u := by
  simp [wave, add_mul, mul_add, Complex.exp_add]

/-- On positive indices the phase of a product is the product of the phases, by
`Real.log_mul` and `Complex.exp_add`. -/
theorem wave_mul {n k : ℕ} (hn : 0 < n) (hk : 0 < k) (t : ℝ) :
    wave (n * k) t = wave n t * wave k t := by
  rw [wave, wave, wave, Nat.cast_mul,
    Real.log_mul (by positivity : (n : ℝ) ≠ 0) (by positivity : (k : ℝ) ≠ 0),
    ofReal_add, ← Complex.exp_add]
  congr 1
  ring

/-- Conjugating a phase reverses the sign of the height, by `Complex.exp_conj`. -/
theorem conj_wave (n : ℕ) (t : ℝ) : conj (wave n t) = wave n (-t) := by
  unfold wave
  generalize Real.log n = r
  simp [← Complex.exp_conj]

/-- Translating an L-series term by `i t` multiplies it by the Dirichlet phase at `t`.
This is `term_mul_exp` at exponential parameter zero. -/
theorem term_shift (a : ℕ → ℂ) (s : ℂ) (t : ℝ) (n : ℕ) :
    LSeries.term a (s + t * I) n = LSeries.term a s n * wave n t := by
  simpa only [ofReal_zero, zero_mul, Complex.exp_zero, mul_one, zero_sub, ofReal_neg, wave]
    using term_mul_exp a s (t * I) 0 n

/-- For real argument, every L-series term of the logarithmic coefficients is the complex
embedding of its norm. This follows from nonnegativity and `Complex.ofReal_cpow`. -/
theorem log_term_real (x : ℝ) (n : ℕ) :
    LSeries.term logCoeff x n = (‖LSeries.term logCoeff x n‖ : ℂ) := by
  by_cases hn : n = 0
  · simp [hn]
  have hp : 0 ≤ vonMangoldt n / Real.log n :=
    div_nonneg vonMangoldt_nonneg (vonMangoldt_nonneg.trans vonMangoldt_le_log)
  rw [LSeries.term_of_ne_zero hn, logCoeff, ← ofReal_natCast,
    ← ofReal_cpow (Nat.cast_nonneg n), ← ofReal_div, norm_real, Real.norm_eq_abs,
    abs_of_nonneg (by positivity)]

variable {m : ℕ}

/-- Sum of the phases at the given shifts with real weights `β`. -/
noncomputable def shiftSum (β α : Fin m → ℝ) (n : ℕ) : ℂ :=
  ∑ k, (β k : ℂ) * wave n (α k)

/-- For nonnegative weights the norm of the shifted phase sum is at most their sum.
This uses `norm_sum_le` and the unit norms of the phases. -/
theorem norm_shiftSum_le {β : Fin m → ℝ} (hβ : ∀ k, 0 ≤ β k) (α : Fin m → ℝ) (n : ℕ) :
    ‖shiftSum β α n‖ ≤ ∑ k, β k := by
  refine (norm_sum_le _ _).trans_eq ?_
  simp [abs_of_nonneg, hβ]

/-- For real weights, the squared norm of the phase sum is the double sum of the weighted
real parts of phases evaluated at the shift differences. -/
theorem norm_shiftSum_sq (β α : Fin m → ℝ) (n : ℕ) :
    ‖shiftSum β α n‖ ^ 2 =
      ∑ j, ∑ k, β j * β k * (wave n (α j - α k)).re := by
  have he : ((‖shiftSum β α n‖ ^ 2 : ℝ) : ℂ) = shiftSum β α n * conj (shiftSum β α n) := by
    rw [← normSq_eq_norm_sq, normSq_eq_conj_mul_self, mul_comm]
  apply_fun re at he
  rw [ofReal_re] at he
  rw [he, shiftSum, map_sum, Finset.sum_mul, re_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Finset.mul_sum, re_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [map_mul, conj_ofReal, conj_wave, sub_eq_add_neg, wave_add]
  rw [show (β j : ℂ) * wave n (α j) * (β k * wave n (-α k)) =
      (β j * β k : ℂ) * (wave n (α j) * wave n (-α k)) by ring]
  simp [mul_re, mul_im]

end MathlibExt.NumberTheory.ShiftedZetaMoments
