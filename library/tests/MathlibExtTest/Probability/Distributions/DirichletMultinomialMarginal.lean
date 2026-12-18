/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Probability.Distributions.DirichletMultinomialMarginal
import Mathlib.Tactic

/-!
# Tests for the Dirichlet–multinomial marginal likelihood

The values are computed from the definition with `Γ(m + 1) = m!`. The parameters `(3, 1)` and
`(2, 1, 3)` contain `3`, with `Γ(3) = 2 ≠ 1`, and the samples `(1, 2)` and `(0, 3, 1)` have
unequal counts, so that the normalizing ratio, the per-category factors and their denominators
all matter.
-/

@[expose] public section

set_option autoImplicit false

open Finset Real MeasureTheory ProbabilityTheory
open scoped Nat ENNReal

namespace MathlibExtTest.Probability.Distributions.DirichletMultinomialMarginal

private theorem gamma_one : Gamma 1 = 1 := Real.Gamma_one

private theorem gamma_two : Gamma 2 = 1 := Real.Gamma_two

private theorem gamma_succ_nat (n : ℕ) (m : ℝ) (hm : m = n + 1) : Gamma m = n ! := by
  rw [hm, Real.Gamma_nat_eq_factorial]

private theorem gamma_three : Gamma 3 = 2 := by
  rw [gamma_succ_nat 2 3 (by norm_num)]; norm_num [Nat.factorial]

private theorem gamma_four : Gamma 4 = 6 := by
  rw [gamma_succ_nat 3 4 (by norm_num)]; norm_num [Nat.factorial]

private theorem gamma_five : Gamma 5 = 24 := by
  rw [gamma_succ_nat 4 5 (by norm_num)]; norm_num [Nat.factorial]

private theorem gamma_six : Gamma 6 = 120 := by
  rw [gamma_succ_nat 5 6 (by norm_num)]; norm_num [Nat.factorial]

private theorem gamma_seven : Gamma 7 = 720 := by
  rw [gamma_succ_nat 6 7 (by norm_num)]; norm_num [Nat.factorial]

/-- With parameters `(3, 1)` and counts `(1, 2)`:
`Γ(4)/Γ(7) · Γ(4)/Γ(3) · Γ(3)/Γ(1) = 6/720 · 3 · 2 = 1/20`. -/
theorem dirichletMarginal_three_one : dirichletMarginal ![(3 : ℝ), 1] ![1, 2] = 1 / 20 := by
  simp only [dirichletMarginal, Fin.sum_univ_two, Fin.prod_univ_two, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val_fin_one]
  norm_num [gamma_one, gamma_three, gamma_four, gamma_seven]

/-- With three categories, parameters `(2, 1, 3)` and counts `(0, 3, 1)`:
`Γ(6)/Γ(10) · Γ(2)/Γ(2) · Γ(4)/Γ(1) · Γ(4)/Γ(3) = 120/362880 · 6 · 3 = 1/168`. -/
example : dirichletMarginal ![(2 : ℝ), 1, 3] ![0, 3, 1] = 1 / 168 := by
  have gamma_ten : Gamma 10 = 362880 := by
    rw [gamma_succ_nat 9 10 (by norm_num)]; norm_num [Nat.factorial]
  simp only [dirichletMarginal, Fin.sum_univ_three, Fin.prod_univ_three, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons]
  norm_num [gamma_one, gamma_two, gamma_three, gamma_four, gamma_six, gamma_ten]

/-- The rising-factorial form at the same data: `3⁽¹⁾ · 1⁽²⁾ / 4⁽³⁾ = 3 · 2 / 120`. -/
example : dirichletMarginal ![(3 : ℝ), 1] ![1, 2] = 3 * 2 / 120 := by
  rw [dirichletMarginal_eq_prod_ascPochhammer (fun i => by fin_cases i <;> norm_num)]
  simp [Fin.sum_univ_two, Fin.prod_univ_two, ascPochhammer_succ_eval]
  norm_num

/-- One more observation of category `0` multiplies by `(3 + 1) / (4 + 3) = 4/7`:
from `1/20` to `1/35`. -/
example : dirichletMarginal ![(3 : ℝ), 1] ![2, 2] = 1 / 35 := by
  simp only [dirichletMarginal, Fin.sum_univ_two, Fin.prod_univ_two, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val_fin_one]
  have gamma_eight : Gamma 8 = 5040 := by
    rw [gamma_succ_nat 7 8 (by norm_num)]; norm_num [Nat.factorial]
  norm_num [gamma_one, gamma_three, gamma_four, gamma_five, gamma_eight]

/-- The sequential update at the same data: adding one observation of category `0` to the
counts `(1, 2)` multiplies `1/20` by `(3 + 1) / (4 + 3)`, which gives `1/35` again. -/
example :
    dirichletMarginal ![(3 : ℝ), 1] (fun i => (![1, 2] : Fin 2 → ℕ) i + if i = 0 then 1 else 0) =
      1 / 35 := by
  rw [dirichletMarginal_add_indicator (fun i => by fin_cases i <;> norm_num),
    dirichletMarginal_three_one]
  simp [Fin.sum_univ_two]
  norm_num

/-- The Dirichlet integral of the likelihood with counts `(1, 2)` against `Dir(3, 1)` is `1/20`. -/
example : ∫⁻ θ, ∏ i, ENNReal.ofReal (θ i) ^ (![1, 2] : Fin 2 → ℕ) i ∂dirichletMeasure ![3, 1] =
    ENNReal.ofReal (1 / 20) := by
  rw [lintegral_prod_pow_dirichletMeasure (fun i => by fin_cases i <;> norm_num)]
  exact congrArg ENNReal.ofReal dirichletMarginal_three_one

/-- Merging the second coordinate for one observation: with `α (i, j) = 1` on `Fin 2 × Fin 2`,
the two pair samples `(0, 0)` and `(0, 1)` each have probability `1/4`, and the first coordinate
alone, with parameters `(2, 2)`, has probability `1/2`. -/
example : ∑ t : Fin 1 → Fin 2, dirichletMarginal (fun _ : Fin 2 × Fin 2 => (1 : ℝ))
      (fun p => #{k | ((fun _ => (0 : Fin 2)) k, t k) = p}) = 1 / 2 := by
  rw [sum_dirichletMarginal_prod (fun _ => one_pos)]
  have : (fun i : Fin 2 => #{k : Fin 1 | (fun _ => (0 : Fin 2)) k = i}) = ![1, 0] := by
    funext i; fin_cases i <;> decide
  rw [this]
  simp only [dirichletMarginal, Fin.sum_univ_two, Fin.prod_univ_two, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val_fin_one]
  norm_num [gamma_one, gamma_two, gamma_four, gamma_five]

/-- The log marginal likelihood is within `O(1 + log n)` of the maximized log-likelihood. -/
example : ∃ K, 0 ≤ K ∧ ∀ c : Fin 2 → ℕ,
    |log (dirichletMarginal ![(3 : ℝ), 1] c) - ∑ i, (c i : ℝ) * log (c i / ∑ j, (c j : ℝ))| ≤
      K * (1 + log (∑ i, (c i : ℝ))) :=
  exists_abs_log_dirichletMarginal_sub_le fun i => by fin_cases i <;> norm_num

end MathlibExtTest.Probability.Distributions.DirichletMultinomialMarginal
