/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.NumberTheory.ShiftedZetaMoments.Energy

/-!
# Mean squares of truncated exponentials

For a majorant on fourth roots of unity, all the terms in the double series for the
average squared norm of the exponential have nonnegative real parts after averaging.
Any finite selection of terms from the exponential series therefore gives a polynomial
with mean square bounded by that of the full exponential.
-/

@[expose] public section

namespace MathlibExt.NumberTheory.ShiftedZetaMoments

open Finset Complex Filter Topology
open scoped ComplexConjugate BigOperators

/-- The terms of degrees strictly less than `M` in the exponential series at `z`. -/
noncomputable def truncExp (M : ℕ) (z : ℂ) : ℂ :=
  ∑ i ∈ range M, z ^ i / i.factorial

variable {P : Finset ℕ} {D : ℝ} {F : ℝ → ℂ} {G : (P → Fin 4) → ℂ}

namespace Majorizes

/-- Multiplying by a nonnegative real number preserves the logarithmic bound. -/
theorem scale (h : Majorizes D F G) {z : ℝ} (hz : 0 ≤ z) :
    Majorizes D (fun t => z * F t) (fun w => z * G w) := by
  simpa only [zero_add] using (const P hz).mul h

/-- Majorization passes to each individual exponential series term, multiplying the
logarithmic index bound by the degree. -/
theorem seriesTerm (h : Majorizes D F G) (i : ℕ) :
    Majorizes (i * D) (fun t => F t ^ i / i.factorial) (fun w => G w ^ i / i.factorial) := by
  simpa only [ofReal_inv, ofReal_natCast, div_eq_inv_mul] using
    (h.pow i).scale (show 0 ≤ (i.factorial : ℝ)⁻¹ by positivity)

/-- With a nonnegative logarithmic bound `D`, truncating the exponential before degree
`M` preserves majorization with bound `M D`. -/
theorem trunc (h : Majorizes D F G) (hD : 0 ≤ D) (M : ℕ) :
    Majorizes (M * D) (fun t => truncExp M (F t)) (fun w => truncExp M (G w)) := by
  exact Majorizes.sum (D := (M : ℝ) * D) (F := fun i t => F t ^ i / i.factorial)
    (G := fun i w => G w ^ i / i.factorial) (range M) (by positivity)
    fun i hi => (h.seriesTerm i).mono (mul_le_mul_of_nonneg_right
      (by exact_mod_cast (mem_range.mp hi).le) hD)

private lemma mean_expand (G : (P → Fin 4) → ℂ) (s : Finset ℕ) :
    (𝔼 w, ‖∑ i ∈ s, G w ^ i / i.factorial‖ ^ 2) =
      ∑ i ∈ s, ∑ j ∈ s, 𝔼 w, (G w ^ i / i.factorial * conj (G w ^ j / j.factorial)).re := by
  have e (z : ℂ) : ‖z‖ ^ 2 = (z * conj z).re := by rw [mul_conj, ofReal_re, normSq_eq_norm_sq]
  simp only [e, map_sum, sum_mul_sum, re_sum, expect_sum_comm]

/-- For any finite set of natural degrees, retaining just those terms of the exponential
series of a majorant gives mean square at most the average of `exp(2 Re G)`. -/
theorem expect_series_le (h : Majorizes D F G) (s : Finset ℕ) :
    (𝔼 w, ‖∑ i ∈ s, G w ^ i / i.factorial‖ ^ 2) ≤ 𝔼 w, Real.exp (2 * (G w).re) := by
  have hlim : Tendsto (fun u : Finset ℕ => 𝔼 w, ‖∑ i ∈ u, G w ^ i / i.factorial‖ ^ 2)
      atTop (𝓝 (𝔼 w, Real.exp (2 * (G w).re))) := by
    simp only [Fintype.expect_eq_sum_div_card]
    apply Tendsto.div_const
    refine tendsto_finsetSum _ fun w _ => ?_
    have hs : HasSum (fun i : ℕ => G w ^ i / i.factorial) (exp (G w)) := by
      rw [Complex.exp_eq_exp_ℂ]
      exact NormedSpace.expSeries_div_hasSum_exp _
    simpa only [norm_exp, two_mul, Real.exp_add, sq] using! hs.norm.pow 2
  apply ge_of_tendsto hlim
  filter_upwards [eventually_ge_atTop s] with u hu
  rw [mean_expand, mean_expand]
  have hpos (i j : ℕ) := (h.seriesTerm i).correlation (h.seriesTerm j)
  refine le_trans (sum_le_sum fun i _ => sum_le_sum_of_subset_of_nonneg hu
    fun j _ _ => hpos i j) ?_
  exact sum_le_sum_of_subset_of_nonneg hu fun i _ _ => sum_nonneg fun j _ => hpos i j

/-- For a majorant `G` on fourth roots of unity, natural `r` and `z > 0`, the average
of `‖G‖^(2r)` is at most `(r! / z^r)²` times the average of `exp(2z Re G)`. -/
theorem expect_pow_le (h : Majorizes D F G) (r : ℕ) {z : ℝ} (hz : 0 < z) :
    (𝔼 w, ‖G w‖ ^ (2 * r)) ≤
      ((r.factorial : ℝ) / z ^ r) ^ 2 * 𝔼 w, Real.exp (2 * z * (G w).re) := by
  have hp := (h.scale hz.le).expect_series_le {r}
  simp only [sum_singleton, norm_div, norm_pow, norm_mul, norm_real, Real.norm_eq_abs,
    abs_of_pos hz, norm_natCast, mul_re, ofReal_re, ofReal_im, zero_mul, sub_zero,
    ← mul_assoc] at hp
  refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_left hp
    (sq_nonneg ((r.factorial : ℝ) / z ^ r)))
  rw [mul_expect]
  refine expect_congr rfl fun w _ => ?_
  rw [Nat.mul_comm, pow_mul, ← mul_pow, mul_pow z]
  have hf : (r.factorial : ℝ) ≠ 0 := by positivity
  field_simp

end Majorizes

end MathlibExt.NumberTheory.ShiftedZetaMoments
