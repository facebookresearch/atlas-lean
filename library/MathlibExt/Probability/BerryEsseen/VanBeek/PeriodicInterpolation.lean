/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.Complex.Circle
public import Mathlib.Analysis.SpecialFunctions.Complex.Log
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.Algebra.Ring.GeomSum
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Trigonometric interpolation on a uniform grid

At the interior nodes of the grid of order `N > 0` we interpolate
the line `x - 1/2` and its derivative. At zero we use the upper or
lower limiting value of this periodic sawtooth. The frequencies
`k` and `N - k` coincide after conjugation on the grid. Combining
them gives the coefficients of the grid values and of the derivative,
even when `N` is even and the two indices agree.
-/

@[expose] public noncomputable section

namespace BerryEsseen.VanBeek

open scoped ComplexConjugate Real

/-- The complex value of `Real.fourierChar` at an argument in turns. -/
abbrev phase (x : ℝ) : ℂ := Real.fourierChar x

/-- By `Real.fourierChar_apply` the complex phase is the exponential
with multiplier `2πi`. -/
theorem phase_eq (x : ℝ) : phase x = Complex.exp (2 * π * Complex.I * x) := by
  rw [phase, Real.fourierChar_apply, Complex.ofReal_mul, Complex.ofReal_mul, Complex.ofReal_ofNat]
  ring_nf

/-- The positive-frequency coefficient at index `k` for the upper
interpolant on the grid of denominator `N`. We use it for `0 < k < N`. -/
def coeff (N k : ℕ) : ℂ :=
  (1 - (k : ℂ) / N) * (1 / N / (1 - phase (k / (N : ℝ)))) +
    Complex.I / (2 * π * N)

/-- The real trigonometric polynomial with constant term `1/(2N)`,
positive-frequency coefficients `coeff N k` for `1 ≤ k < N` and
conjugate coefficients at negative frequencies. -/
def upper (N : ℕ) (x : ℝ) : ℝ :=
  1 / (2 * N) + 2 * (∑ k ∈ Finset.Ico 1 N, coeff N k * phase (k * x)).re

/-- The reflected lower interpolant, with the opposite constant term. -/
def lower (N : ℕ) (x : ℝ) : ℝ := -upper N (-x)

variable {N k j : ℕ}

/-- The phase of a sum is the product of the phases by `AddChar.map_add_eq_mul`. -/
theorem phase_add (x y : ℝ) : phase (x + y) = phase x * phase y := by
  simp only [phase, AddChar.map_add_eq_mul, Circle.coe_mul]

/-- Reversing the argument conjugates the phase by `AddChar.map_neg_eq_inv`
and `Circle.coe_inv_eq_conj`. -/
theorem phase_neg (x : ℝ) : phase (-x) = conj (phase x) := by
  simp only [phase, AddChar.map_neg_eq_inv, Circle.coe_inv_eq_conj]

/-- The phase of zero is one by `AddChar.map_zero_eq_one`. -/
theorem phase_zero : phase 0 = 1 := by simp [phase]

/-- A natural multiple of the argument raises the phase to a power
by `AddChar.map_nsmul_eq_pow`. -/
theorem phase_nat_mul (k : ℕ) (x : ℝ) : phase (k * x) = phase x ^ k := by
  rw [← nsmul_eq_mul, phase, phase, AddChar.map_nsmul_eq_pow, Circle.coe_pow]

/-- The phase is one-periodic by `Complex.exp_two_pi_mul_I`. -/
theorem phase_periodic : Function.Periodic phase 1 := by
  intro x
  rw [phase_add, show phase 1 = 1 by simp [phase_eq], mul_one]

/-- On the open unit interval the phase does not equal one, by
`Complex.exp_eq_one_iff`. -/
theorem phase_ne_one {x : ℝ} (h₀ : 0 < x) (h₁ : x < 1) : phase x ≠ 1 := by
  rw [phase_eq]
  intro he
  obtain ⟨m, hm⟩ := Complex.exp_eq_one_iff.mp he
  have hn : (2 : ℂ) * π * Complex.I ≠ 0 := by simp [Real.pi_ne_zero]
  rw [mul_comm] at hm
  have heq : x = m := by exact_mod_cast mul_right_cancel₀ hn hm
  rw [heq] at h₀ h₁
  have : (0 : ℤ) < m := by exact_mod_cast h₀
  have : m < (1 : ℤ) := by exact_mod_cast h₁
  omega

/-- Differentiation at frequency `k` multiplies the phase by `2πik`,
by `HasDerivAt.cexp`. -/
theorem hasDerivAt_phase (k : ℕ) (x : ℝ) :
    HasDerivAt (fun t : ℝ => phase (k * t))
      (2 * π * Complex.I * k * phase (k * x)) x := by
  have hd := (((hasDerivAt_id' x).const_mul (k : ℝ)).ofReal_comp.const_mul
    (2 * π * Complex.I)).cexp
  simpa only [phase_eq, mul_one, Complex.ofReal_natCast, mul_comm] using hd

/-- The derivative of the upper interpolant is the finite Fourier sum
with each coefficient multiplied by the corresponding `2πik`. -/
theorem hasDerivAt_upper (N : ℕ) (x : ℝ) :
    HasDerivAt (upper N) (2 * (∑ k ∈ Finset.Ico 1 N,
      (2 * π * Complex.I * k * coeff N k) * phase (k * x)).re) x := by
  have hd := HasDerivAt.fun_sum (u := Finset.Ico 1 N)
    (fun k _ => (hasDerivAt_phase k x).const_mul (coeff N k))
  have hr := Complex.reCLM.hasFDerivAt.comp_hasDerivAt x hd
  refine HasDerivAt.const_add (1 / (2 * (N : ℝ))) (HasDerivAt.const_mul 2 ?_)
  convert hr using 1
  · rfl
  change _ = (∑ k ∈ Finset.Ico 1 N, coeff N k * (2 * π * Complex.I * k * phase (k * x))).re
  congr 1
  exact Finset.sum_congr rfl fun _ _ => by ring

private theorem phase_grid (hN : 0 < N) (j : ℕ) :
    phase (j / (N : ℝ)) ^ N = 1 := by
  have hn : (N : ℝ) ≠ 0 := by positivity
  rw [← phase_nat_mul, mul_div_cancel₀ _ hn, ← mul_one (j : ℝ), phase_nat_mul]
  simp [phase_eq, Complex.exp_two_pi_mul_I]

private theorem grid_sum (hj : j < N) :
    (∑ k ∈ Finset.Ico 1 N, phase (k * (j / (N : ℝ)))) =
      if j = 0 then (N : ℂ) - 1 else -1 := by
  have hn : 0 < N := by omega
  simp only [phase_nat_mul]
  rw [Finset.sum_Ico_eq_sub _ hn, Finset.sum_range_one, pow_zero]
  by_cases hz : j = 0
  · simp [hz, phase_zero]
  have hr : (j : ℝ) < N := by exact_mod_cast hj
  have he := phase_ne_one (show 0 < (j : ℝ) / N by positivity)
    ((div_lt_one (by positivity : (0 : ℝ) < N)).mpr hr)
  rw [ite_eq_right hz, geom_sum_eq he, phase_grid hn]
  simp

private theorem complement (hN : 0 < N) (hk : k ≤ N) (j : ℕ) :
    conj (phase ((↑(N - k) : ℝ) * (j / (N : ℝ)))) = phase (k * (j / (N : ℝ))) := by
  have hn : (N : ℝ) ≠ 0 := by positivity
  rw [← phase_neg, Nat.cast_sub hk,
    show -(((N : ℝ) - k) * (j / N)) = k * (j / (N : ℝ)) - j * 1 by field_simp; ring]
  exact (phase_periodic.nat_mul j).sub_eq _

private theorem fold_grid (hN : 0 < N) (j : ℕ) (c : ℕ → ℂ) :
    (↑(2 * (∑ k ∈ Finset.Ico 1 N, c k * phase (k * (j / (N : ℝ)))).re) : ℂ) =
      ∑ k ∈ Finset.Ico 1 N, (c k + conj (c (N - k))) * phase (k * (j / (N : ℝ))) := by
  rw [← Complex.add_conj, map_sum]
  simp only [add_mul, Finset.sum_add_distrib]
  congr 1
  symm
  refine Finset.sum_nbij' (N - ·) (N - ·) ?_ ?_ ?_ ?_ ?_
  · simp only [Finset.mem_Ico]; omega
  · simp only [Finset.mem_Ico]; omega
  · simp only [Finset.mem_Ico]; omega
  · simp only [Finset.mem_Ico]; omega
  intro k hk
  rw [map_mul, complement hN (Finset.mem_Ico.mp hk).2.le]

private def weight (N k : ℕ) : ℂ := 1 / N / (1 - phase (k / (N : ℝ)))

private theorem pair_coeff (hN : 0 < N) (hk : k ≤ N) :
    coeff N k + conj (coeff N (N - k)) = weight N k ∧
    (2 * π * Complex.I * k * coeff N k) + conj (2 * π * Complex.I * ↑(N-k) * coeff N (N-k)) =
      -1 := by
  have hn : (N : ℂ) ≠ 0 := by exact_mod_cast hN.ne'
  have hp : (π : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
  have he : conj (phase (↑(N - k) / (N : ℝ))) = phase (k / (N : ℝ)) := by
    simpa only [Nat.cast_one, ← mul_div_assoc, mul_one] using complement hN hk 1
  simp only [coeff, map_mul, map_add, map_div₀, map_sub, map_one, Complex.conj_ofNat,
    Complex.conj_natCast, Complex.conj_I, Complex.conj_ofReal, he]
  simp only [Nat.cast_sub hk]
  generalize hw : 1 / (N : ℂ) / (1 - phase (k / (N : ℝ))) = y
  constructor
  · rw [weight, hw]
    field_simp
    ring
  · field_simp
    ring_nf
    simp

private theorem weight_real (h : k ∈ Finset.Ico 1 N) :
    (weight N k).re = 1 / (2 * (N : ℝ)) := by
  obtain ⟨hk, hkn⟩ := Finset.mem_Ico.mp h
  have hn : 0 < N := by omega
  have hc : (N : ℂ) ≠ 0 := by exact_mod_cast hn.ne'
  have hk' : 0 < k := hk
  have he := phase_ne_one (show 0 < (k : ℝ) / N by positivity)
    ((div_lt_one (by positivity : (0 : ℝ) < N)).mpr (by exact_mod_cast hkn))
  have hi : conj (phase (k / (N : ℝ))) = (phase (k / (N : ℝ)))⁻¹ := by
    rw [← phase_neg, phase_eq, phase_eq, Complex.ofReal_neg, mul_neg, Complex.exp_neg]
  have ht : phase (k / (N : ℝ)) ≠ 0 := Complex.exp_ne_zero _
  apply mul_left_cancel₀ (show (2 : ℝ) ≠ 0 by norm_num)
  apply Complex.ofReal_injective
  rw [← Complex.add_conj, weight]
  simp only [map_div₀, map_sub, map_one, hi, Complex.conj_natCast,
    Complex.ofReal_mul, Complex.ofReal_div, Complex.ofReal_one, Complex.ofReal_ofNat,
    Complex.ofReal_natCast]
  have h₁ := sub_ne_zero.mpr he.symm
  have h₂ := sub_ne_zero.mpr (inv_ne_one.mpr he).symm
  field_simp
  ring

private theorem upper_grid (hN : 0 < N) (j : ℕ) :
    (upper N (j / (N : ℝ)) : ℂ) = 1 / (2 * N) +
      ∑ k ∈ Finset.Ico 1 N, weight N k * phase (k * (j / (N : ℝ))) := by
  rw [upper, Complex.ofReal_add, fold_grid hN]
  push_cast
  congr 1
  exact Finset.sum_congr rfl fun k hk => by
    rw [(pair_coeff hN (Finset.mem_Ico.mp hk).2.le).1]

/-- At zero the upper interpolant of any positive order takes value `1/2`. -/
theorem upper_zero (hN : 0 < N) : upper N 0 = 1 / 2 := by
  have h := congrArg Complex.re (upper_grid hN 0)
  rw [← Complex.ofReal_natCast, ← Complex.ofReal_ofNat, ← Complex.ofReal_mul,
    ← Complex.ofReal_one, ← Complex.ofReal_div] at h
  simp only [Complex.ofReal_re, Nat.cast_zero, zero_div, mul_zero, phase_zero, mul_one,
    Complex.add_re, Complex.re_sum] at h
  rw [h, Finset.sum_congr rfl (fun k hk => weight_real hk), Finset.sum_const,
    nsmul_eq_mul, Nat.card_Ico, Nat.cast_sub hN, Nat.cast_one]
  field_simp
  ring

private theorem upper_step (hj : j < N) :
    upper N ((j + 1 : ℕ) / (N : ℝ)) - upper N (j / (N : ℝ)) =
      1 / N - if j = 0 then 1 else 0 := by
  have hn : 0 < N := by omega
  have hc : (N : ℂ) ≠ 0 := by exact_mod_cast hn.ne'
  apply Complex.ofReal_injective
  rw [Complex.ofReal_sub, upper_grid hn, upper_grid hn, add_sub_add_left_eq_sub,
    ← Finset.sum_sub_distrib]
  calc
    _ = (-(1 : ℂ) / N) * ∑ k ∈ Finset.Ico 1 N, phase (k * (j / (N : ℝ))) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun k hk => ?_
      obtain ⟨hk, hkn⟩ := Finset.mem_Ico.mp hk
      have hk' : 0 < k := hk
      have he := phase_ne_one (show 0 < (k : ℝ) / N by positivity)
        ((div_lt_one (by positivity : (0 : ℝ) < N)).mpr (by exact_mod_cast hkn))
      have hd := sub_ne_zero.mpr he.symm
      rw [Nat.cast_add, Nat.cast_one, add_div, mul_add, phase_add, ← mul_div_assoc,
        ← mul_div_assoc, mul_one, weight]
      field_simp
      ring
    _ = _ := by
      rw [grid_sum hj]
      by_cases hz : j = 0 <;> simp [hz] <;> field_simp ; ring

/-- For every interior grid point `j/N`, the upper interpolant has
value `j/N - 1/2`. -/
theorem upper_node (hj : 0 < j) (hjn : j < N) :
    upper N (j / (N : ℝ)) = j / (N : ℝ) - 1 / 2 := by
  induction j with
  | zero => omega
  | succ j ih =>
    have h := upper_step (show j < N by omega)
    rcases eq_or_ne j 0 with rfl | hne
    · simp only [Nat.cast_zero, zero_div, upper_zero (show 0 < N by omega), ↓reduceIte,
        Nat.cast_one, zero_add] at h
      rw [Nat.cast_one]
      linarith
    rw [ih (by omega) (by omega), ite_eq_right hne] at h
    rw [Nat.cast_succ, add_div] at h ⊢
    linarith

/-- On the grid of positive denominator `N`, the derivative of the
upper interpolant is `1-N` at zero and one at every interior grid point. -/
theorem upper_deriv_node (hj : j < N) :
    HasDerivAt (upper N) (if j = 0 then 1 - N else (1 : ℝ)) (j / (N : ℝ)) := by
  have hn : 0 < N := by omega
  convert hasDerivAt_upper N (j / (N : ℝ)) using 1
  apply Complex.ofReal_injective
  rw [fold_grid hn]
  symm
  calc
    _ = (-1 : ℂ) * ∑ k ∈ Finset.Ico 1 N, phase (k * (j / (N : ℝ))) := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun k hk => by
        rw [(pair_coeff hn (Finset.mem_Ico.mp hk).2.le).2]
    _ = _ := by rw [grid_sum hj]; split <;> simp

/-- The upper interpolant is one-periodic for any order. -/
theorem upper_periodic (N : ℕ) : Function.Periodic (upper N) 1 := by
  intro x
  unfold upper
  simp only [phase_nat_mul, phase_periodic x]

/-- At zero the reflected interpolant of any positive order takes value `-1/2`. -/
theorem lower_zero (hN : 0 < N) : lower N 0 = -(1 / 2) := by
  rw [lower, neg_zero, upper_zero hN]

private theorem reflect_grid (hj : j ≤ N) (hn : 0 < N) :
    (↑(N - j) : ℝ) / N = -(j / (N : ℝ)) + 1 := by
  rw [Nat.cast_sub hj]
  field_simp
  ring

/-- At every interior grid point the lower interpolant takes the
same value `j/N - 1/2` as the upper interpolant. -/
theorem lower_node (hj : 0 < j) (hjn : j < N) :
    lower N (j / (N : ℝ)) = j / (N : ℝ) - 1 / 2 := by
  have he := reflect_grid hjn.le (show 0 < N by omega)
  rw [lower, ← upper_periodic N (-(j / (N : ℝ))), ← he,
    upper_node (show 0 < N - j by omega) (show N - j < N by omega), he]
  ring

/-- The derivative of the lower interpolant agrees with that of the
upper one at each node `j/N` for `0 ≤ j < N`, including zero. -/
theorem lower_deriv_node (hj : j < N) :
    HasDerivAt (lower N) (if j = 0 then 1 - N else (1 : ℝ)) (j / (N : ℝ)) := by
  have ho : HasDerivAt (upper N) (if j = 0 then 1 - N else (1 : ℝ)) (-(j / (N : ℝ))) := by
    rcases eq_or_ne j 0 with rfl | hne
    · simpa using upper_deriv_node hj
    have hd := upper_deriv_node (show N - j < N by omega)
    rw [reflect_grid hj.le (by omega), ite_eq_right (show N - j ≠ 0 by omega)] at hd
    rw [ite_eq_right hne]
    have h := hd.comp (-(j / (N : ℝ))) ((hasDerivAt_id' (-(j / (N : ℝ)))).add_const (1 : ℝ))
    simpa only [Function.comp_def, upper_periodic N _, mul_one] using h
  have h := (ho.comp (j / (N : ℝ)) (hasDerivAt_id' _).neg).neg
  simp only [Pi.neg_def, Function.comp_def, mul_neg, mul_one, neg_neg] at h
  exact h

end BerryEsseen.VanBeek
