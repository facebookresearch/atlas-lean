/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Logics.SumsOfSquares
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

open MvPolynomial Cslib.Logic.SoS
open scoped BigOperators

namespace Cslib.Logic.SoSTests

local notation "P[" n "]" => MvPolynomial (Fin n) ℝ
local notation "x" => (X (0 : Fin 2) : P[2])
local notation "y" => (X (1 : Fin 2) : P[2])

private theorem x_sq_sos : IsSumSq (x ^ 2) := by
  simpa only [pow_two] using IsSumSq.mul_self x

private theorem first_product_degree : ((x + 1) * x ^ 2).totalDegree = 3 := by
  rw [show (x + 1) * x ^ 2 = x ^ 3 + x ^ 2 by ring,
    totalDegree_add_eq_left_of_totalDegree_lt (by simp [totalDegree_X_pow]), totalDegree_X_pow]

-- The cubic terms cancel across products, but still count toward degree and size.
-- The monomial x² occurs both in the free summand and in the first product.
example : InequalityDerivation {x + 1, -x} 3 (2 * x ^ 2 + 1) 1
    (x ^ 2) ![x + 1, -x] ![x ^ 2, x ^ 2] := by
  classical
  refine inequalityDerivation_iff.mpr ⟨⟨x_sq_sos, by simp [totalDegree_X_pow]⟩, ?_, ?_⟩
  · intro i
    fin_cases i
    · exact ⟨Or.inl (by simp), x_sq_sos, by simpa using first_product_degree.le⟩
    · refine ⟨Or.inl (by simp), x_sq_sos, ?_⟩
      change ((-x) * x ^ 2).totalDegree ≤ 3
      rw [show (-x) * x ^ 2 = -(x ^ 3) by ring, totalDegree_neg, totalDegree_X_pow]
  · simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, C_1]
    ring

example : ¬ InequalityDerivation {x + 1, -x} 2 (2 * x ^ 2 + 1) 1
    (x ^ 2) ![x + 1, -x] ![x ^ 2, x ^ 2] := by
  classical
  intro h
  have hd := ((inequalityDerivation_iff.mp h).2.1 0).2.2
  change ((x + 1) * x ^ 2).totalDegree ≤ 2 at hd
  rw [first_product_degree] at hd
  omega

example : degree (x ^ 2) ![(x + 1) * x ^ 2, (-x) * x ^ 2] = 3 := by
  apply le_antisymm
  · refine degree_le_iff.mpr ⟨by simp [totalDegree_X_pow], ?_⟩
    intro i
    fin_cases i
    · exact first_product_degree.le
    · change ((-x) * x ^ 2).totalDegree ≤ 3
      rw [show (-x) * x ^ 2 = -(x ^ 3) by ring, totalDegree_neg, totalDegree_X_pow]
  · have hd := totalDegree_le_degree (x ^ 2) ![(x + 1) * x ^ 2, (-x) * x ^ 2] 0
    change ((x + 1) * x ^ 2).totalDegree ≤ _ at hd
    simpa only [first_product_degree] using hd

private theorem first_product_support_card : ((x + 1) * x ^ 2).support.card = 2 := by
  classical
  let a : Fin 2 →₀ ℕ := Finsupp.single 0 3
  let b : Fin 2 →₀ ℕ := Finsupp.single 0 2
  have hab : a ≠ b := by
    intro h
    have := congrArg (fun f : Fin 2 →₀ ℕ => f 0) h
    simp [a, b] at this
  have hab' : Finsupp.single (0 : Fin 2) (3 : ℕ) ≠ Finsupp.single 0 2 := hab
  have hs : (x ^ 3 + x ^ 2).support = {a, b} := by
    ext t
    by_cases ha : t = a
    · subst t
      simp [mem_support_iff, AddMonoidAlgebra.coeff_add, Finsupp.add_apply,
        coeff_X_pow, a, b, hab']
    · by_cases hb : t = b
      · subst t
        simp [mem_support_iff, AddMonoidAlgebra.coeff_add, Finsupp.add_apply,
          coeff_X_pow, a, b, Ne.symm hab']
      · simp [mem_support_iff, AddMonoidAlgebra.coeff_add, Finsupp.add_apply,
          coeff_X_pow, a, b, ha, hb, Ne.symm ha, Ne.symm hb]
  rw [show (x + 1) * x ^ 2 = x ^ 3 + x ^ 2 by ring, hs]
  simp [hab]

example : monomialSize (x ^ 2) ![(x + 1) * x ^ 2, (-x) * x ^ 2] = 4 := by
  rw [monomialSize_succ, monomialSize_succ, monomialSize_empty]
  change ((x + 1) * x ^ 2).support.card + (((-x) * x ^ 2).support.card + (x ^ 2).support.card) = 4
  rw [first_product_support_card, show (-x) * x ^ 2 = -(x ^ 3) by ring, support_neg]
  simp [support_X_pow]

-- Degree zero and an empty family: even a high-degree allowed premise times zero costs nothing.
example : InequalityDerivation {x ^ 3} 0 1 0 1 ![x ^ 3] ![0] := by
  classical
  refine inequalityDerivation_iff.mpr ⟨⟨IsSumSq.one, by simp⟩, ?_, by simp⟩
  intro i
  fin_cases i
  simp

-- A nonzero use of the same premise cannot exploit truncation of d - deg(a).
example : ¬ InequalityDerivation {x ^ 3} 2 (x ^ 3) 0 0 ![x ^ 3] ![1] := by
  intro h
  have hd := ((inequalityDerivation_iff.mp h).2.1 0).2.2
  change ((x ^ 3) * 1).totalDegree ≤ 2 at hd
  rw [mul_one, totalDegree_X_pow] at hd
  omega

example : degree (0 : P[0]) (Fin.elim0 : Fin 0 → P[0]) = 0 ∧
    monomialSize (0 : P[0]) (Fin.elim0 : Fin 0 → P[0]) = 0 := by
  exact ⟨Nat.eq_zero_of_le_zero (degree_le_iff.mpr ⟨by simp, fun i => i.elim0⟩), by simp⟩

private theorem boolean_degree : (x ^ 2 - x).totalDegree = 2 := by
  rw [sub_eq_add_neg, totalDegree_add_eq_left_of_totalDegree_lt, totalDegree_X_pow]
  rw [totalDegree_neg, totalDegree_X, totalDegree_X_pow]
  decide

-- Both Boolean directions are available without any input premises.
example : InequalityDerivation (∅ : Finset P[2]) 2 0 0 0 ![x ^ 2 - x, x - x ^ 2] ![1, 1] := by
  refine inequalityDerivation_iff.mpr ⟨⟨IsSumSq.zero, by simp⟩, ?_, ?_⟩
  · intro i
    fin_cases i
    · refine ⟨Or.inr ⟨0, Or.inl rfl⟩, IsSumSq.one, ?_⟩
      change ((x ^ 2 - x) * 1).totalDegree ≤ 2
      rw [mul_one, boolean_degree]
    · refine ⟨Or.inr ⟨0, Or.inr rfl⟩, IsSumSq.one, ?_⟩
      change ((x - x ^ 2) * 1).totalDegree ≤ 2
      rw [mul_one, show x - x ^ 2 = -(x ^ 2 - x) by ring, totalDegree_neg, boolean_degree]
  · simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, mul_one, zero_add,
      map_zero, sub_zero]
    ring

-- The sole constant premise contributes -1 at degree zero in both refutation forms.
example : InequalityRefutation ({-1} : Finset P[0]) 0 0 ![-1] ![1] := by
  refine inequalityRefutation_iff.mpr ⟨⟨IsSumSq.zero, by simp⟩, ?_, by simp⟩
  intro i
  fin_cases i
  simp [totalDegree_neg]

example : InequalityRefutation {-1 - x ^ 2} 2 (x ^ 2) ![-1 - x ^ 2] ![1] ∧
    degree (x ^ 2) (fun i : Fin 1 => ![-1 - x ^ 2] i * ![1] i) = 2 := by
  -- The quadratic terms cancel in the identity, but each contributes to the degree.
  have hp : (-1 - x ^ 2).totalDegree = 2 := by
    rw [sub_eq_add_neg, totalDegree_add_eq_right_of_totalDegree_lt, totalDegree_neg,
      totalDegree_X_pow]
    rw [totalDegree_neg, totalDegree_neg, totalDegree_one, totalDegree_X_pow]
    decide
  have hr : InequalityRefutation {-1 - x ^ 2} 2 (x ^ 2) ![-1 - x ^ 2] ![1] := by
    refine inequalityRefutation_iff.mpr ⟨⟨x_sq_sos, by simp [totalDegree_X_pow]⟩, ?_, ?_⟩
    · intro i
      fin_cases i
      refine ⟨Or.inl (by simp), IsSumSq.one, ?_⟩
      change ((-1 - x ^ 2) * 1).totalDegree ≤ 2
      rw [mul_one, hp]
    · simp only [Fin.sum_univ_one, Matrix.cons_val_zero, mul_one]
      ring
  refine ⟨hr, ?_⟩
  rw [degree_of_inequalityRefutation hr, Finset.univ_unique, Finset.sup_singleton]
  change ((-1 - x ^ 2) * 1).totalDegree = 2
  rw [mul_one, hp]

example : EquationRefutation (![1] : Fin 1 → P[2]) 0 0 ![-1] (fun _ => 0) := by
  refine equationRefutation_iff.mpr ⟨⟨IsSumSq.zero, by simp⟩, ?_, by simp, by simp⟩
  intro i
  fin_cases i
  simp [totalDegree_neg]

private theorem y_mul_x_degree : (y * x).totalDegree = 2 := by
  rw [totalDegree_mul_of_isDomain (X_ne_zero _) (X_ne_zero _), totalDegree_X, totalDegree_X]

-- A linear multiplier for an equation and a negative multiplier for a Boolean equation.
example : MixedDerivation {x} ![x] 2 (x + y * x - (x ^ 2 - x)) 0 0 ![x] ![1] ![y] ![-1, 0] := by
  refine mixedDerivation_iff.mpr ⟨⟨IsSumSq.zero, by simp⟩, ?_, ?_, ?_, ?_⟩
  · intro i
    fin_cases i
    simp
  · intro i
    fin_cases i
    exact y_mul_x_degree.le
  · intro j
    fin_cases j
    · change ((-1 : P[2]) * (x ^ 2 - x)).totalDegree ≤ 2
      rw [neg_one_mul, totalDegree_neg, boolean_degree]
    · simp
  · simp [Fin.sum_univ_two, sub_eq_add_neg]

-- Splitting the equation x = 0 into two opposite inequalities cannot give y*x at this budget.
example (qPos qNeg : P[2]) (hsPos : IsSumSq qPos) (hsNeg : IsSumSq qNeg)
    (hdPos : (x * qPos).totalDegree ≤ 2) (hdNeg : (-x * qNeg).totalDegree ≤ 2) :
    x * qPos + (-x) * qNeg ≠ y * x := by
  have hdeg := totalDegree_split_multiplier_le (X_ne_zero _) hsPos hsNeg hdPos hdNeg
  rw [totalDegree_X] at hdeg
  have hle := totalDegree_mul (qPos - qNeg) x
  rw [totalDegree_X] at hle
  intro h
  have heq : (qPos - qNeg) * x = y * x := by
    rw [← h]
    ring
  rw [heq, y_mul_x_degree] at hle
  omega

-- At budget 3, the split with multipliers x² and 1 attains the bound: deg(x² - 1) = 2.
example : (x ^ 2 - 1).totalDegree = 2 * ((3 - totalDegree x) / 2) := by
  have hPos : (x * x ^ 2).totalDegree ≤ 3 := by
    rw [show x * x ^ 2 = x ^ 3 by ring, totalDegree_X_pow]
  have hNeg : ((-x) * 1).totalDegree ≤ 3 := by
    rw [mul_one, totalDegree_neg, totalDegree_X]
    decide
  apply le_antisymm
  · exact totalDegree_split_multiplier_le (X_ne_zero _) x_sq_sos IsSumSq.one hPos hNeg
  · have hlt : (-1 : P[2]).totalDegree < (x ^ 2).totalDegree := by
      rw [totalDegree_neg, totalDegree_one, totalDegree_X_pow]
      decide
    rw [sub_eq_add_neg, totalDegree_add_eq_left_of_totalDegree_lt hlt, totalDegree_X_pow,
      totalDegree_X]

end Cslib.Logic.SoSTests
