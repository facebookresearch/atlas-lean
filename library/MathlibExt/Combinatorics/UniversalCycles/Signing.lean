/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Series
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Simultaneously balancing polynomially many local counts
-/

namespace MathlibExt.Combinatorics.UniversalCycles

private def signed (w : ℝ) (b : Bool) := if b then w else -w

private theorem moment {A : Type*} [Fintype A] [DecidableEq A] (w : A → ℝ)
    (bound : ∀ i, |w i| ≤ 1) (t : ℝ) :
    (∑ b : A → Bool, Real.exp (t * ∑ i, signed (w i) (b i))) ≤
      2 ^ Fintype.card A * Real.exp (Fintype.card A * (t ^ 2 / 2)) := by
  classical
  have each (i : A) : (∑ b : Bool, Real.exp (t * signed (w i) b)) ≤ 2 * Real.exp (t ^ 2 / 2) := by
    rw [Fintype.sum_bool]; simp only [signed, Bool.false_eq_true, ↓reduceIte, mul_neg]
    have h := Real.cosh_le_exp_half_sq (t * w i)
    rw [Real.cosh_eq] at h
    have le : (w i) ^ 2 ≤ 1 := by
      have h₁ := abs_le.mp (bound i)
      nlinarith [mul_nonneg (sub_nonneg.mpr h₁.2) (show 0 ≤ 1 + w i by linarith [h₁.1])]
    have he := Real.exp_le_exp.mpr (show (t * w i) ^ 2 / 2 ≤ t ^ 2 / 2 by
      rw [mul_pow]; nlinarith [mul_le_mul_of_nonneg_left le (sq_nonneg t)])
    linarith
  calc
    _ = ∑ b : A → Bool, ∏ i, Real.exp (t * signed (w i) (b i)) := Finset.sum_congr rfl fun b _ ↦ by
      rw [Finset.mul_sum, Real.exp_sum]
    _ = ∏ i, ∑ b : Bool, Real.exp (t * signed (w i) b) :=
      (Fintype.prod_sum (κ := fun _ : A ↦ Bool) (fun i b ↦ Real.exp (t * signed (w i) b))).symm
    _ ≤ ∏ _i : A, 2 * Real.exp (t ^ 2 / 2) := Finset.prod_le_prod₀
      (fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ (Real.exp_pos _).le) (fun i _ ↦ each i)
    _ = _ := by simp [mul_pow, Real.exp_nat_mul]

/-- **A single signing for a finite list of tests.** Let each of $h$ tests have real
coefficients of absolute value at most one on $n$ coordinates. For $t>0$ and a real
threshold $u$, if $2h\exp(nt^2/2)<\exp(tu)$, one choice of signs makes every signed
test sum lie strictly between $-u$ and $u$. The list is fixed before the signs are chosen.

Source: [S. Glock, D. Kühn, A. Lo and D. Osthus, *The existence of designs via iterative
absorption: hypergraph $F$-designs for arbitrary $F$* (abstract, design and absorption framework;
here: vertex sampling; finite signing argument)][glockKuhnLoOsthus2023]. -/
public theorem simultaneous_signing {I A : Type*} [Fintype I] [Fintype A] (w : I → A → ℝ)
    (bounded : ∀ i j, |w i j| ≤ 1) (t u : ℝ) (ht : 0 < t)
    (room : 2 * Fintype.card I * Real.exp (Fintype.card A * (t ^ 2 / 2)) < Real.exp (t * u)) :
    ∃ b : A → Bool, ∀ i, |∑ j, (if b j then w i j else -(w i j))| < u := by
  classical
  let score (b : A → Bool) (i : I) := ∑ j, signed (w i j) (b j)
  let cost (b : A → Bool) (i : I) := Real.exp (t * score b i) + Real.exp (-t * score b i)
  have total : (∑ b, ∑ i, cost b i) < ∑ _b : A → Bool, Real.exp (t * u) := calc
    _ = ∑ i, ∑ b, cost b i := Finset.sum_comm
    _ ≤ ∑ _i : I, (2 : ℝ) ^ Fintype.card A * (2 * Real.exp (Fintype.card A * (t ^ 2 / 2))) := by
      apply Finset.sum_le_sum; intro i _
      simp only [cost, Finset.sum_add_distrib]
      have plus := moment (w i) (bounded i) t
      have minus := moment (w i) (bounded i) (-t)
      rw [neg_sq] at minus
      dsimp only [score]; linarith
    _ < _ := by
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_bool,
        nsmul_eq_mul, Nat.cast_pow, Nat.cast_ofNat]
      convert mul_lt_mul_of_pos_left room (by positivity : (0 : ℝ) < 2 ^ Fintype.card A) using 1
      ring
  obtain ⟨b, _, cheap⟩ := Finset.exists_lt_of_sum_lt total
  refine ⟨b, fun i ↦ ?_⟩
  have one := (Finset.single_le_sum (f := cost b) (fun j _ ↦ add_nonneg (Real.exp_pos _).le
    (Real.exp_pos _).le) (Finset.mem_univ i)).trans_lt cheap
  have upper := Real.exp_lt_exp.mp ((lt_add_of_pos_right _ (Real.exp_pos _)).trans one)
  have lower := Real.exp_lt_exp.mp ((lt_add_of_pos_left _ (Real.exp_pos _)).trans one)
  change |score b i| < u
  dsimp only [cost] at one
  apply abs_lt.mpr
  refine ⟨?_, (mul_lt_mul_iff_right₀ ht).mp upper⟩
  have h := (mul_lt_mul_iff_right₀ ht).mp (show t * (-score b i) < t * u by linarith)
  linarith

end MathlibExt.Combinatorics.UniversalCycles
