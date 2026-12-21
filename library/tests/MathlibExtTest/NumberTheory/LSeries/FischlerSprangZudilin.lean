/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import all MathlibExt.NumberTheory.LSeries.FischlerSprangZudilin
import Mathlib.NumberTheory.LSeries.HurwitzZetaValues

/-! # Tests for the Fischler–Sprang–Zudilin linear forms

The smallest admissible parameters are $s = 3$, $D = 1$, $n = 2$, where
$R_2(t) = 2 (t - 2)(t - 1) t (t + 1)(t + 2)(t + 3)(t + 4) / (t (t + 1)(t + 2))^4$. Its
partial-fraction coefficients, computed with exact rational arithmetic, are checked against the
uniqueness theorem; they give $\rho_3 = -60$ and $\rho_{0,1} = 577/8$, and the main theorem then
evaluates $r_{2,1} = \sum_{m \ge 1} R_2(m + 1)$ as $577/8 - 60\,\zeta(3)$.
-/

namespace MathlibExtTest.NumberTheory.LSeries.FischlerSprangZudilin

open _root_.FischlerSprangZudilin Finset

/-- The partial-fraction coefficients $a_{i,k}$ for $s = 3$, $D = 1$, $n = 2$. -/
private def table : ℕ → ℕ → ℚ
  | 1, 0 => 95 | 1, 1 => -190 | 1, 2 => 95
  | 2, 0 => -65 / 2 | 2, 1 => 0 | 2, 2 => 65 / 2
  | 3, 0 => 6 | 3, 1 => -72 | 3, 2 => 6
  | _, _ => 0

/-- The decomposition with the coefficients of `table` holds for every `t > 0`. -/
private lemma ratFun_three_one_two {t : ℝ} (ht : 0 < t) :
    ratFun 3 1 2 t = ∑ i ∈ Icc 1 3, ∑ k ∈ range (2 + 1), (table i k : ℝ) / (t + k) ^ i := by
  have h1 : t + 1 ≠ 0 := by positivity
  have h2 : t + 2 ≠ 0 := by positivity
  rw [show Icc 1 3 = {1, 2, 3} by decide]
  simp only [ratFun, prod_range_succ, prod_range_zero, sum_range_succ, sum_range_zero, table]
  norm_num
  field_simp
  ring

/-- By uniqueness, `table` gives the partial-fraction coefficients. -/
private lemma coeff_three_one_two {i k : ℕ} (hi : 1 ≤ i) (his : i ≤ 3) (hk : k ≤ 2) :
    coeff 3 1 2 i k = table i k := by
  have h := coeff_unique (s := 3) (D := 1) (n := 2) (by norm_num) (by norm_num)
    (b := fun i k => (table i k : ℝ)) (fun t ht => ratFun_three_one_two ht) hi his hk
  exact_mod_cast h.symm

/-- The odd coefficient: $\rho_3 = -60$. -/
example : rho 3 1 2 3 = -60 := by
  norm_num [rho, sum_range_succ, coeff_three_one_two, table]

/-- The even coefficient vanishes, by computation and by `rho_eq_zero_of_even`. -/
example : rho 3 1 2 2 = 0 ∧ rho 3 1 2 2 = 0 :=
  ⟨by norm_num [rho, sum_range_succ, coeff_three_one_two, table],
    rho_eq_zero_of_even (by norm_num) (by decide) (by norm_num) (by decide) (by decide)⟩

/-- The constant term: $\rho_{0,1} = 577/8$. -/
example : rhoZero 3 1 2 1 = 577 / 8 := by
  simp only [rhoZero, show Icc 1 3 = {1, 2, 3} by decide, sum_range_succ, sum_range_zero]
  norm_num [coeff_three_one_two, table]

/-- The main theorem for $s = 3$, $D = 1$, $n = 2$, $j = 1$:
$\sum_{m \ge 1} R_2(m + 1) = \rho_{0,1} + \rho_3\, \zeta(3, 1)$. -/
example : (linearForm 3 1 2 1 : ℂ) =
    (rhoZero 3 1 2 1 : ℂ) + (rho 3 1 2 3 : ℂ) * riemannZeta 3 := by
  rw [linearForm_eq (by norm_num) (by decide) (by norm_num) (by decide) le_rfl le_rfl,
    show (Icc 3 3).filter Odd = {3} by decide, sum_singleton, Nat.cast_one, div_one,
    AddCircle.coe_period, HurwitzZeta.hurwitzZeta_zero]
  norm_num

end MathlibExtTest.NumberTheory.LSeries.FischlerSprangZudilin
