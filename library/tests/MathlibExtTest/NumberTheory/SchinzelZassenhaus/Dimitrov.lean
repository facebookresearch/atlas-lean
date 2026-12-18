/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.SchinzelZassenhaus.Defs
import MathlibExt.NumberTheory.SchinzelZassenhaus.Dimitrov
import MathlibExt.NumberTheory.SchinzelZassenhaus.Graeffe
import MathlibExt.NumberTheory.SchinzelZassenhaus.Kronecker
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.NumberTheory.NumberField.House
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Tests for Dimitrov's proof of the Schinzel–Zassenhaus conjecture

* The `2 × 2` Hankel determinant is `b₀ b₂ - b₁²`.
* The Graeffe transform of `X - a` is `X - a²`.
* The pairwise-distance product of two points is their distance.
* Kronecker's criterion applies to a geometric sequence, whose Hankel determinants of size at
  least `2` vanish.
* For `α = 2` in `ℚ` there is one embedding into `ℂ` and one argument, so Dimitrov's bound reads
  `2 ^ (1 / 4) ≤ house 2`.
-/

namespace MathlibExtTest.NumberTheory.SchinzelZassenhaus.Dimitrov

open Polynomial MathlibExt.NumberTheory.SchinzelZassenhaus
open MathlibExt.NumberTheory.SchinzelZassenhausWanted.NumberTheory

example {R : Type*} [CommRing R] (b : ℕ → R) :
    (Matrix.hankelFin 2 b).det = b 0 * b 2 - b 1 ^ 2 := by
  simp [Matrix.det_fin_two]
  ring

example (a : ℤ) : graeffe (X - C a) = X - C (a ^ 2) := by
  have hE : contract 2 (X - C a) = C (-a) := by
    ext n
    rw [coeff_contract two_ne_zero]
    rcases n with _ | n
    · simp [coeff_X, coeff_C, -eq_intCast]
    · simp [coeff_X, coeff_C, -eq_intCast]
      omega
  have hO : contract 2 (X - C a).divX = 1 := by
    ext n
    rw [coeff_contract two_ne_zero, coeff_divX]
    rcases n with _ | n <;> simp [coeff_X, coeff_one, -eq_intCast]
  rw [graeffe, natDegree_X_sub_C, hE, hO]
  simp only [C_neg, map_pow]
  ring

example (z w : ℂ) : vandermondeAbs ![z, w] = ‖z - w‖ := by
  rw [vandermondeAbs, Finset.prod_filter, Fintype.prod_prod_type]
  simp [Fin.prod_univ_two]

-- The Hankel matrix of `rⁿ` is `D J D` with `D = diag (rⁱ)` and `J` the all-ones matrix.
example (r : ℚ) : ∃ p q : ℚ[X], q.coeff 0 ≠ 0 ∧
    (q : PowerSeries ℚ) * PowerSeries.mk (fun n => r ^ n) = (p : PowerSeries ℚ) := by
  refine exists_rational_of_eventually_det_hankelFin_eq_zero _ ?_
  filter_upwards [Filter.eventually_ge_atTop 2] with k hk
  have hD : Matrix.hankelFin k (fun n => r ^ n) =
      Matrix.diagonal (fun i : Fin k => r ^ (i : ℕ)) * Matrix.of (fun _ _ => (1 : ℚ)) *
        Matrix.diagonal (fun i : Fin k => r ^ (i : ℕ)) := by
    ext i j
    simp [Matrix.diagonal_mul, Matrix.mul_diagonal, pow_add]
  have hJ : (Matrix.of fun _ _ : Fin k => (1 : ℚ)).det = 0 :=
    Matrix.det_zero_of_row_eq (i := ⟨0, by omega⟩) (j := ⟨1, by omega⟩)
      (by simp [Fin.ext_iff]) (by ext; simp)
  rw [hD, Matrix.det_mul, Matrix.det_mul, hJ, mul_zero, zero_mul]

-- `2 ∈ ℚ` is a nonzero algebraic integer of infinite order with one argument, `0`.
example : (2 : ℝ) ^ (1 / 4 : ℝ) ≤ NumberField.house (2 : ℚ) := by
  have hint : IsIntegral ℤ (2 : ℚ) := by
    simpa using isIntegral_algebraMap (R := ℤ) (A := ℚ) (x := 2)
  have hfin : ¬ IsOfFinOrder (2 : ℚ) := by
    rw [isOfFinOrder_iff_pow_eq_one]
    rintro ⟨n, hn, h⟩
    exact (one_lt_pow₀ (by norm_num : (1 : ℚ) < 2) hn.ne').ne' h
  have hcard : (Finset.univ.image fun σ : ℚ →+* ℂ ↦ (σ 2).arg).card = 1 := by
    have : Nonempty (ℚ →+* ℂ) := ⟨Rat.castHom ℂ⟩
    simp [map_ofNat, Finset.image_const Finset.univ_nonempty]
  have h := dimitrov (2 : ℚ) hint two_ne_zero hfin
  rw [hcard] at h
  norm_num at h ⊢
  exact h

end MathlibExtTest.NumberTheory.SchinzelZassenhaus.Dimitrov
