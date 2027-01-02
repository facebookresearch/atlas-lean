/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Basic.Complex.Basic
public import Mathlib.Analysis.Complex.Exponential
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Field.GeomSum
import Mathlib.Analysis.Complex.Trigonometric
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.Normed.Group.Basic

/-!
# Phase-estimation coefficient bound

For `0 < N` and a real offset `δ`, `peAmp N δ` is the normalized geometric sum
`(1 / N) * ∑ y < N, exp (2 * π * i * δ * y)`. With `N = 2 ^ m` it is the coefficient in equation
(5.3) of §5 of R. Cleve, A. Ekert, C. Macchiavello and M. Mosca, "Quantum algorithms revisited"
(arXiv:quant-ph/9708016). There `δ` is the offset of the phase from its best `m`-bit estimate,
and the coefficient is the amplitude of that estimate after the inverse quantum Fourier
transform.

This module proves the analytic step of that argument: when `|δ| ≤ 1 / (2 * N)`, the squared
norm of `peAmp N δ` is at least `4 / π ^ 2` (equation (5.4) for `N = 2 ^ m`). The proof uses the
closed form of the geometric sum (equation (5.3)) and a chord bound from Jordan's inequality.
The results bound a scalar coefficient for a given offset. They do not choose the nearest
outcome, relate the coefficient to the inverse quantum Fourier transform or model measurement,
so they do not state the success probability of phase estimation.
-/

@[expose] public section

open BigOperators Real

namespace MathlibExt.Quantum.PhaseEstimationAnalytic

/-- **Phase-estimation coefficient.** For `N : ℕ` and a real offset `δ`,
`peAmp N δ = (1 / N) * ∑ y ∈ Finset.range N, exp (2 * π * i * δ * y)`. For `N = 2 ^ m` this is
the normalized geometric sum of Cleve et al., equation (5.3). -/
noncomputable def peAmp (N : ℕ) (δ : ℝ) : ℂ :=
  (1 / N : ℂ) * ∑ y ∈ Finset.range N, Complex.exp (2 * π * Complex.I * δ * y)

/-- **Chord bound from Jordan's inequality.** For a real `θ` with `|θ| ≤ π`,
`2 / π * |θ| ≤ ‖1 - exp (i * θ)‖`. -/
theorem norm_one_sub_exp_ge (θ : ℝ) (hθ : |θ| ≤ π) :
    2 / π * |θ| ≤ ‖1 - Complex.exp (Complex.I * θ)‖ := by
  rw [norm_sub_rev, Complex.norm_exp_I_mul_ofReal_sub_one, norm_mul, Real.norm_two,
    Real.norm_eq_abs]
  have h : |θ / 2| = |θ| / 2 := by rw [abs_div, abs_two]
  have hsin := Real.mul_abs_le_abs_sin (x := θ / 2) (by linarith)
  rw [h] at hsin
  linarith

/-- **Closed form of the coefficient.** For `0 < N` and an offset `δ` with
`exp (2 * π * i * δ) ≠ 1`, summing the geometric series gives
`peAmp N δ = (1 / N) * (1 - exp (2 * π * i * δ) ^ N) / (1 - exp (2 * π * i * δ))`
(Cleve et al., equation (5.3)). -/
theorem peAmp_eq_div (N : ℕ) (δ : ℝ) (hN : 0 < N)
    (hω : Complex.exp (2 * π * Complex.I * δ) ≠ 1) :
    peAmp N δ =
      (1 / N) * (1 - Complex.exp (2 * π * Complex.I * δ) ^ N) /
        (1 - Complex.exp (2 * π * Complex.I * δ)) := by
  have hterm : ∀ y ∈ Finset.range N,
      Complex.exp (2 * π * Complex.I * δ * y) =
        Complex.exp (2 * π * Complex.I * δ) ^ y := by
    intro y _
    have harg : (2 * π * Complex.I * δ * y : ℂ) =
        (y : ℂ) * (2 * π * Complex.I * δ) := by
      ring
    rw [harg]
    exact Complex.exp_nat_mul _ y
  have hNℂ : ((N : ℂ)) ≠ 0 := by exact_mod_cast ne_of_gt hN
  have hsub : Complex.exp (2 * π * Complex.I * δ) - 1 ≠ 0 := sub_ne_zero.mpr hω
  have hsub' : (1 : ℂ) - Complex.exp (2 * π * Complex.I * δ) ≠ 0 :=
    sub_ne_zero.mpr (Ne.symm hω)
  unfold peAmp
  rw [Finset.sum_congr rfl hterm, geom_sum_eq hω N]
  field_simp
  ring

/-- **Coefficient at offset zero.** For `0 < N`, `peAmp N 0 = 1`. -/
theorem peAmp_zero (N : ℕ) (hN : 0 < N) : peAmp N 0 = 1 := by
  have hexp : ∀ y ∈ Finset.range N,
      Complex.exp (2 * π * Complex.I * (0 : ℝ) * y) = 1 := by
    intro y _
    have h0 : (2 * π * Complex.I * (0 : ℝ) * y : ℂ) = 0 := by simp
    rw [h0, Complex.exp_zero]
  have hNℂ : ((N : ℂ)) ≠ 0 := by exact_mod_cast ne_of_gt hN
  unfold peAmp
  rw [Finset.sum_congr rfl hexp, Finset.sum_const, Finset.card_range, nsmul_eq_mul,
    mul_one]
  exact one_div_mul_cancel hNℂ

/-- **Coefficient bound.** For `0 < N` and a real offset `δ` with `|δ| ≤ 1 / (2 * N)`, `δ = 0`
included, `4 / π ^ 2 ≤ ‖peAmp N δ‖ ^ 2`. -/
theorem four_div_pi_sq_le_normSq_peAmp (N : ℕ) (hN : 0 < N) (δ : ℝ)
    (hδ : |δ| ≤ 1 / (2 * N)) : 4 / π ^ 2 ≤ ‖peAmp N δ‖ ^ 2 := by
  obtain rfl | hδ0 := eq_or_ne δ 0
  · rw [peAmp_zero N hN, norm_one, one_pow, div_le_one (by positivity)]
    nlinarith [Real.pi_gt_three]
  have hnum : 2 / π * (|2 * π * δ| * N) ≤ ‖1 - Complex.exp (2 * π * Complex.I * δ) ^ N‖ := by
    have hθ : |2 * π * δ| * N ≤ π := by
      rw [le_div_iff₀ (by positivity)] at hδ
      rw [abs_mul, abs_of_pos Real.two_pi_pos]
      nlinarith [Real.pi_pos]
    have hωN : Complex.exp (2 * π * Complex.I * δ) ^ N =
        Complex.exp (Complex.I * (2 * π * δ * N : ℝ)) := by
      rw [← Complex.exp_nat_mul]
      push_cast
      ring_nf
    have habs : |2 * π * δ * N| = |2 * π * δ| * N := by rw [abs_mul, Nat.abs_cast]
    rw [hωN, ← habs]
    exact norm_one_sub_exp_ge _ (habs.trans_le hθ)
  have hden : ‖1 - Complex.exp (2 * π * Complex.I * δ)‖ ≤ |2 * π * δ| := by
    have hω : 2 * π * Complex.I * δ = Complex.I * (2 * π * δ : ℝ) := by
      push_cast
      ring
    rw [norm_sub_rev, hω]
    exact Real.norm_exp_I_mul_ofReal_sub_one_le
  have hω1 : Complex.exp (2 * π * Complex.I * δ) ≠ 1 := by
    intro h
    rw [h, one_pow, sub_self, norm_zero] at hnum
    exact hnum.not_gt (by positivity)
  have hge : 2 / π ≤ ‖peAmp N δ‖ := by
    rw [peAmp_eq_div N δ hN hω1, norm_div, norm_mul, norm_div, norm_one, Complex.norm_natCast,
      le_div_iff₀ (norm_pos_iff.mpr (sub_ne_zero.mpr hω1.symm))]
    calc 2 / π * ‖1 - Complex.exp (2 * π * Complex.I * δ)‖ ≤ 2 / π * |2 * π * δ| := by gcongr
      _ = 1 / N * (2 / π * (|2 * π * δ| * N)) := by field_simp
      _ ≤ _ := by gcongr
  calc 4 / π ^ 2 = (2 / π) ^ 2 := by ring
    _ ≤ _ := by gcongr

/-- **Coefficient bound for `N = 2 ^ m`.** For an offset `δ` with `0 < |δ|` and
`|δ| ≤ 1 / 2 ^ (m + 1)`, `4 / π ^ 2 ≤ ‖peAmp (2 ^ m) δ‖ ^ 2`. This is the inequality of
Cleve et al., equation (5.4), under the source's hypotheses on `δ`. The bound itself does not
need `0 < |δ|`: `four_div_pi_sq_le_normSq_peAmp` allows `δ = 0`. -/
theorem four_div_pi_sq_le_normSq_peAmp_two_pow (m : ℕ) (δ : ℝ) (_hδ : 0 < |δ|)
    (hδm : |δ| ≤ 1 / 2 ^ (m + 1)) : 4 / π ^ 2 ≤ ‖peAmp (2 ^ m) δ‖ ^ 2 := by
  have h2m : 0 < 2 ^ m := by positivity
  refine four_div_pi_sq_le_normSq_peAmp (2 ^ m) h2m δ ?_
  have heq : (2 : ℝ) * (((2 ^ m : ℕ)) : ℝ) = 2 ^ (m + 1) := by
    push_cast
    rw [pow_succ']
  rw [heq]
  exact hδm

end MathlibExt.Quantum.PhaseEstimationAnalytic
