/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.NumberTheory.Height.AsymptoticDobrowolski
public import MathlibExt.NumberTheory.Height.StewartDegreeBound
import Mathlib.NumberTheory.Bertrand

/-!
# Blanksby–Montgomery lower bound for the Mahler measure

We prove `blanksbyMontgomery_degreeBound` by retaining the exponent estimate in the
Vandermonde argument of the companion Stewart module. For a prime between `6d` and
`12d`, the discriminant comparison forces a power of the measure with exponent at
most `52d²` to exceed `9^d`. This gives a lower bound even before the logarithmic
factor is introduced.
-/

@[expose] public section

namespace MathlibExt.NumberTheory.AsymptoticDobrowolski

open NumberField

section Helpers

open Polynomial Finset

private theorem degreeBound (α : ℂ)
    (hα : IsAlgebraic ℚ α) (hα0 : α ≠ 0) (hroot : ¬IsOfFinOrder α)
    (hd : 2 ≤ (minpoly ℚ α).natDegree) :
    1 + 1 / (52 * (minpoly ℚ α).natDegree) <
      algebraicMahlerMeasure α := by
  open Polynomial in
  set d := (minpoly ℚ α).natDegree with hd_def
  have hdR : (2 : ℝ) ≤ d := by exact_mod_cast hd
  have hden_pos : 0 < 52 * (d : ℝ) := by positivity
  have hPdeg : (positivePrimitiveIntMinpoly α).natDegree = d :=
    positivePrimitiveIntMinpoly_natDegree_eq α
  have hlc := positivePrimitiveIntMinpoly_leadingCoeff_pos α
  have hM1 := one_le_algebraicMahlerMeasure α
  by_cases hlc1 : (positivePrimitiveIntMinpoly α).leadingCoeff = 1
  · have hPm : (positivePrimitiveIntMinpoly α).Monic := hlc1
    have hint : IsIntegral ℚ α := hα.isIntegral
    have hPf : (positivePrimitiveIntMinpoly α).map (Int.castRingHom ℚ) = minpoly ℚ α := by
      have hroot0 : aeval α ((positivePrimitiveIntMinpoly α).map (Int.castRingHom ℚ)) = 0 := by
        have h := positivePrimitiveIntMinpoly_eval₂_at α hα
        rw [aeval_def, eval₂_map]
        convert h using 2
        exact RingHom.ext_int _ _
      have hdvd := minpoly.dvd ℚ α hroot0
      exact eq_of_monic_of_dvd_of_natDegree_le (minpoly.monic hint) (hPm.map _) hdvd
        (by rw [hPm.natDegree_map, hPdeg])
    have hMeq : algebraicMahlerMeasure α =
        (((positivePrimitiveIntMinpoly α).map (Int.castRingHom ℂ)).roots.map
          fun x => max 1 ‖x‖).prod := by
      have hdef : algebraicMahlerMeasure α =
          ((positivePrimitiveIntMinpoly α).map (Int.castRingHom ℂ)).mahlerMeasure := rfl
      rw [hdef, mahlerMeasure_eq_leadingCoeff_mul_prod_roots, (hPm.map _).leadingCoeff, norm_one,
        one_mul]
    obtain ⟨p, hp, hp6, hp12⟩ := Nat.exists_prime_lt_and_le_two_mul (6 * d) (by omega)
    have hdp : (positivePrimitiveIntMinpoly α).natDegree + 2 ≤ p := by
      rw [hPdeg]
      omega
    have hmain := prime_pow_le_mul_prod_roots_pow α _ hPm hPf hα0 hroot hp hdp
    rw [← hMeq, hPdeg] at hmain
    by_contra hcon
    push Not at hcon
    set M := algebraicMahlerMeasure α with hM
    set K := (p + 1) * (2 * (2 * d - 1)) with hK
    have hKn : K ≤ 52 * d * d := by
      have h1 : p + 1 ≤ 12 * d + 1 := by omega
      have h2 : 2 * (2 * d - 1) ≤ 4 * d := by omega
      calc K ≤ (12 * d + 1) * (4 * d) := Nat.mul_le_mul h1 h2
        _ ≤ 52 * d * d := by nlinarith
    have hKR : (K : ℝ) ≤ 52 * d * d := by exact_mod_cast hKn
    have hcK : (K : ℝ) * (1 / (52 * (d : ℝ))) ≤ d := by
      rw [mul_one_div, div_le_iff₀ hden_pos]
      linarith
    have hMK : M ^ K ≤ Real.exp d := by
      calc M ^ K ≤ (1 + 1 / (52 * (d : ℝ))) ^ K :=
            pow_le_pow_left₀ (by linarith) hcon K
        _ ≤ Real.exp (1 / (52 * (d : ℝ))) ^ K := by
            gcongr
            linarith [Real.add_one_le_exp (1 / (52 * (d : ℝ)))]
        _ = Real.exp ((K : ℝ) * (1 / (52 * (d : ℝ)))) :=
            (Real.exp_nat_mul _ K).symm
        _ ≤ Real.exp d := Real.exp_le_exp.mpr hcK
    have hexp : Real.exp d < 3 ^ d := by
      have h := Real.exp_nat_mul 1 d
      rw [mul_one] at h
      rw [h]
      exact pow_lt_pow_left₀ (Real.exp_one_lt_d9.trans (by norm_num)) (Real.exp_pos 1).le
        (by omega)
    have h6 : ((6 * d : ℕ) : ℝ) ^ (2 * d) < (p : ℝ) ^ (2 * d) :=
      pow_lt_pow_left₀ (by exact_mod_cast hp6) (by positivity) (by omega)
    have h9 : ((6 * d : ℕ) : ℝ) ^ (2 * d) = 9 ^ d * ((2 * d : ℕ) : ℝ) ^ (2 * d) := by
      push_cast
      rw [show (6 : ℝ) * d = 3 * (2 * d) by ring, mul_pow, pow_mul]
      norm_num
    have hpos : 0 < ((2 * d : ℕ) : ℝ) ^ (2 * d) := by positivity
    have hlt := lt_trans (h6.trans_le hmain)
      (mul_lt_mul_of_pos_left ((hMK.trans_lt hexp).trans_le
        (pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 3) (by norm_num : (3 : ℝ) ≤ 9) d)) hpos)
    rw [h9, mul_comm] at hlt
    exact lt_irrefl _ hlt
  · have h2 : (2 : ℤ) ≤ (positivePrimitiveIntMinpoly α).leadingCoeff := by omega
    have hM2 : (2 : ℝ) ≤ algebraicMahlerMeasure α := by
      calc (2 : ℝ) ≤ ((positivePrimitiveIntMinpoly α).leadingCoeff : ℝ) := by exact_mod_cast h2
        _ = ‖(positivePrimitiveIntMinpoly α).leadingCoeff‖ := by
            rw [Int.norm_eq_abs, abs_of_pos (by exact_mod_cast hlc)]
        _ ≤ algebraicMahlerMeasure α :=
            Polynomial.leadingCoeff_le_mapMahlerMeasure _ _ Complex.isometry_intCast
    have hc : 1 / (52 * (d : ℝ)) < 1 := by
      rw [div_lt_one hden_pos]
      nlinarith
    linarith

end Helpers

/-- **Blanksby–Montgomery lower bound for the Mahler measure.** Let $\alpha$ be a nonzero complex
number that is algebraic over $\mathbb{Q}$ and is not a root of unity, and let $d$ be the degree
of its minimal polynomial over $\mathbb{Q}$. If $d \ge 2$, then the algebraic Mahler measure
$M(\alpha)$ satisfies $M(\alpha) > 1 + \frac{1}{52\, d \log(6d)}$, with $\log$ the natural
logarithm.

Source: Blanksby--Montgomery, the strict degree-dependent bound quoted by Voutier. -/
public theorem blanksbyMontgomery_degreeBound (α : ℂ)
    (hα : IsAlgebraic ℚ α) (hα0 : α ≠ 0) (hroot : ¬IsOfFinOrder α)
    (hd : 2 ≤ (minpoly ℚ α).natDegree) :
    1 + 1 / (52 * (minpoly ℚ α).natDegree * Real.log (6 * (minpoly ℚ α).natDegree)) <
      algebraicMahlerMeasure α := by
  have hdR : (2 : ℝ) ≤ (minpoly ℚ α).natDegree := by exact_mod_cast hd
  have hlog : 1 ≤ Real.log (6 * (minpoly ℚ α).natDegree) := by
    rw [Real.le_log_iff_exp_le (by positivity)]
    linarith [Real.exp_one_lt_d9]
  refine lt_of_le_of_lt (add_le_add_right ?_ _) (degreeBound α hα hα0 hroot hd)
  exact one_div_le_one_div_of_le (by positivity) (le_mul_of_one_le_right (by positivity) hlog)

end MathlibExt.NumberTheory.AsymptoticDobrowolski
