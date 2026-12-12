/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.NumberTheory.ArithmeticFunction.ElMarraki.Identities
public import Mathlib.Analysis.Asymptotics.Defs
import Mathlib.Analysis.SpecialFunctions.Log.Sum
import Mathlib.NumberTheory.Harmonic.Bounds
import Mathlib.NumberTheory.LSeries.WeakPNT

/-!
# The mean value of the Möbius function

In the estimate for the logarithmically weighted sum, the prime number theorem supplies a
bound for the prime-power remainder with arbitrarily small linear coefficient. Removing
the logarithmic weight costs only a linear error.

## References

* A. J. Hildebrand, *Introduction to Analytic Number Theory*, Math 531 lecture notes,
  Fall 2005, version 2013.01.07, §3.4, Theorem 3.8, (3.14) and pp. 97–99.
-/

open Filter Finset
open scoped ArithmeticFunction.Moebius ArithmeticFunction.vonMangoldt Asymptotics

namespace MetaMathlibExt.ElMarraki

private lemma rho_bound (δ : ℝ) (hδ : 0 < δ) :
    ∃ C ≥ 0, ∀ t : ℝ, 0 ≤ t → |rho t| ≤ δ * t + C := by
  obtain ⟨T, hT⟩ := eventually_atTop.1 (Chebyshev.isEquivalent_psi_id.isLittleO.bound hδ)
  let R := max T 1
  have hR : 0 ≤ R := le_trans zero_le_one (le_max_right _ _)
  refine ⟨Chebyshev.psi R + R + 1, by positivity [Chebyshev.psi_nonneg R], fun t ht => ?_⟩
  have hfloor := Nat.floor_le ht
  unfold rho
  by_cases h : R ≤ t
  · have hψ := hT t ((le_max_left _ _).trans h)
    simp only [Pi.sub_apply, id_eq, Real.norm_eq_abs, abs_of_nonneg ht] at hψ
    calc
      _ ≤ |Chebyshev.psi t - t| + |t - ⌊t⌋₊| := abs_sub_le _ _ _
      _ ≤ δ * t + 1 := by
        rw [abs_of_nonneg (sub_nonneg.mpr hfloor)]
        linarith [Nat.lt_floor_add_one t]
      _ ≤ _ := by linarith [Chebyshev.psi_nonneg R]
  · calc
      _ ≤ |Chebyshev.psi t| + |(⌊t⌋₊ : ℝ)| := abs_sub _ _
      _ ≤ _ := by
        rw [abs_of_nonneg (Chebyshev.psi_nonneg _), abs_of_nonneg (Nat.cast_nonneg _)]
        linarith [Chebyshev.psi_mono (le_of_not_ge h), mul_nonneg hδ.le ht]

-- At y = 1 the two boundary terms in the hyperbola identity cancel.
private lemma weighted_identity {x : ℝ} (hx : 1 ≤ x) :
    -N x - 1 = ∑ j ∈ Icc 1 ⌊x⌋₊, (μ j : ℝ) * rho (x / j) := by
  have h₁ : rho 1 = -1 := by simp [rho, Chebyshev.psi_eq_zero_of_le_one]
  simpa [h₁] using el_marraki_lemma3 (y := 1) hx zero_lt_one

private lemma weighted_bound {x δ C : ℝ} (hx : 1 ≤ x) (hδ : 0 ≤ δ) (hC : 0 ≤ C)
    (h : ∀ t : ℝ, 0 ≤ t → |rho t| ≤ δ * t + C) :
    |N x| ≤ (δ * x) * (1 + Real.log x) + C * x + 1 := by
  have hx₀ : 0 ≤ x := zero_le_one.trans hx
  let S := Icc 1 ⌊x⌋₊
  have hsum : |∑ j ∈ S, (μ j : ℝ) * rho (x / j)| ≤
      ∑ j ∈ S, ((δ * x) * (j : ℝ)⁻¹ + C) := by
    refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun j _ => ?_)
    have hμ : |(μ j : ℝ)| ≤ 1 := by exact_mod_cast ArithmeticFunction.abs_moebius_le_one (n := j)
    rw [abs_mul]
    calc
      _ ≤ 1 * |rho (x / j)| := mul_le_mul_of_nonneg_right hμ (abs_nonneg _)
      _ ≤ _ := by simpa [div_eq_mul_inv, mul_assoc] using h (x / j) (by positivity)
  have hh : ∑ j ∈ S, (j : ℝ)⁻¹ ≤ 1 + Real.log x := by
    simpa only [S, harmonic_eq_sum_Icc, Rat.cast_sum, Rat.cast_inv, Rat.cast_natCast] using
      harmonic_floor_le_one_add_log x hx
  have hc : (#S : ℝ) ≤ x := by simpa [S, Nat.card_Icc] using Nat.floor_le hx₀
  rw [sum_add_distrib, ← mul_sum, sum_const, nsmul_eq_mul] at hsum
  rw [← weighted_identity hx] at hsum
  have hn := abs_sub (N x + 1) 1
  have he : -N x - 1 = -(N x + 1) := by ring
  rw [he, abs_neg] at hsum
  simp only [add_sub_cancel_right, abs_one] at hn
  linarith [mul_le_mul_of_nonneg_left hh (mul_nonneg hδ hx₀), mul_le_mul_of_nonneg_right hc hC]

private lemma weight_error {x : ℝ} (hx : 1 ≤ x) : |M x * Real.log x - N x| ≤ 2 * x := by
  have hx₀ := zero_le_one.trans hx
  have hf := Nat.floor_le hx₀
  change |(∑ n ∈ Icc 1 ⌊x⌋₊, (μ n : ℝ)) * Real.log x -
    ∑ n ∈ Icc 1 ⌊x⌋₊, (μ n : ℝ) * Real.log n| ≤ 2 * x
  rw [sum_mul, ← sum_sub_distrib]
  calc
    _ ≤ ∑ j ∈ Icc 1 ⌊x⌋₊, (Real.log x - Real.log j) := by
      refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun j hj => ?_)
      have hj₀ : 0 < (j : ℝ) := by exact_mod_cast (mem_Icc.mp hj).1
      have hjx : (j : ℝ) ≤ x := (Nat.le_floor_iff hx₀).mp (mem_Icc.mp hj).2
      have hjlog := sub_nonneg.mpr (Real.log_le_log hj₀ hjx)
      rw [← mul_sub, abs_mul, abs_of_nonneg hjlog]
      have hμ : |(μ j : ℝ)| ≤ 1 := by exact_mod_cast ArithmeticFunction.abs_moebius_le_one (n := j)
      simpa using mul_le_mul_of_nonneg_right hμ hjlog
    _ ≤ _ := by
      rw [sum_sub_distrib, sum_const, Nat.card_Icc, nsmul_eq_mul]
      simp only [Nat.add_sub_cancel]
      have hs := Real.le_sum_log' hx
      rw [← Icc_add_one_left_eq_Ioc, zero_add] at hs
      linarith [mul_le_mul_of_nonneg_right hf (Real.log_nonneg hx)]

/-- **Zero mean of the Möbius function.** For real $x$ tending to infinity,
$M(x)=o(x)$, where $M(x)=\sum_{1\le n\le x}\mu(n)$ and $\mu$ is the Möbius function.
Source: A. J. Hildebrand, *Introduction to Analytic Number Theory*, version 2013.01.07,
§3.4, Theorem 3.8, (3.14). -/
public theorem isLittleO_mertensSum_id : M =o[atTop] id := by
  refine Asymptotics.isLittleO_iff.mpr fun ε hε => ?_
  obtain ⟨C, hC, hρ⟩ := rho_bound (ε / 2) (by positivity)
  filter_upwards [eventually_gt_atTop (1 : ℝ),
    Real.tendsto_log_atTop.eventually_ge_atTop ((ε / 2 + C + 3) / (ε / 2))] with x hx hlog
  have hx₀ : 0 ≤ x := by linarith
  have hbudget := (div_le_iff₀ (by positivity : 0 < ε / 2)).mp hlog
  have hw := weighted_bound hx.le (by positivity : 0 ≤ ε / 2) hC hρ
  have habs := abs_add_le (M x * Real.log x - N x) (N x)
  rw [sub_add_cancel, abs_mul, abs_of_pos (Real.log_pos hx)] at habs
  simp only [id_eq, Real.norm_eq_abs, abs_of_nonneg hx₀]
  apply (mul_le_mul_iff_left₀ (Real.log_pos hx)).mp
  nlinarith [weight_error hx.le, mul_le_mul_of_nonneg_right hbudget hx₀]

end MetaMathlibExt.ElMarraki
