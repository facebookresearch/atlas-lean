/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Data.Nat.Fib.Basic
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Data.Int.Fib.Lemmas
import Mathlib.Algebra.Order.Ring.Star
import Mathlib.Algebra.Order.Star.Int
import Mathlib.Tactic.LinearCombination
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Tactic.Linarith.Frontend

@[expose] public section

namespace MetaMathlibExt

open scoped BigOperators Matrix

private def Cfun : Nat → Int := fun j => Finset.sum (Finset.Icc 1 j)
  (fun i => (-1 : Int) ^ (i + 1) * Nat.fib i)

private def Mmat : Matrix (Fin 3) (Fin 3) Int := !![2, -1, 0; 0, 0, 1; -1, 0, 2]

private theorem fib_steps (m : Nat) :
    (Nat.fib (m + 2) : Int) = Nat.fib m + (Nat.fib (m + 1) : Int) ∧
    (Nat.fib (m + 3) : Int) = Nat.fib (m + 1) + (Nat.fib (m + 2) : Int) := by
  constructor
  · exact_mod_cast Nat.fib_add_two (n := m)
  · exact_mod_cast Nat.fib_add_two (n := m + 1)

private theorem Cfun_eq (j : Nat) :
    Cfun j = (-1 : Int) ^ j * ((Nat.fib j : Int) - Nat.fib (j + 1)) + 1 := by
  induction j with
  | zero => simp [Cfun]
  | succ j ih =>
    simp only [Cfun] at ih ⊢
    rw [Finset.sum_Icc_succ_top (Nat.succ_pos j), ih, show j + 1 + 1 = j + 2 from rfl,
      Nat.fib_add_two, Nat.cast_add]
    ring

private theorem C_odd (n : Nat) : Cfun (2 * n + 1) = (Nat.fib (2 * n) : Int) + 1 := by
  rw [Cfun_eq, (odd_two_mul_add_one n).neg_one_pow, (fib_steps (2 * n)).1]
  ring

private theorem C_even_all (n : Nat) :
    Cfun (2 * n) = (Nat.fib (2 * n) : Int) - (Nat.fib (2 * n + 1) : Int) + 1 := by
  rw [Cfun_eq, (even_two_mul n).neg_one_pow, one_mul]

private theorem Mpow_entries : ∀ n : Nat,
    ((Mmat ^ (n+1)) 1 0 = 1 - (Nat.fib (2*n+1) : Int)) ∧
    ((Mmat ^ (n+1)) 1 1 = (Nat.fib (2*n+1) : Int) - (Nat.fib (2*n) : Int) - 1) ∧
    ((Mmat ^ (n+1)) 1 2 = (Nat.fib (2*n) : Int) + 1) ∧
    ((Mmat ^ (n+1)) 2 0 = 1 - (Nat.fib (2*n+3) : Int)) ∧
    ((Mmat ^ (n+1)) 2 1 = (Nat.fib (2*n+1) : Int) - 1) ∧
    ((Mmat ^ (n+1)) 2 2 = (Nat.fib (2*n+2) : Int) + 1) := by
  have m00 : Mmat 0 0 = 2 := by decide
  have m01 : Mmat 0 1 = -1 := by decide
  have m02 : Mmat 0 2 = 0 := by decide
  have m10 : Mmat 1 0 = 0 := by decide
  have m11 : Mmat 1 1 = 0 := by decide
  have m12 : Mmat 1 2 = 1 := by decide
  have m20 : Mmat 2 0 = -1 := by decide
  have m21 : Mmat 2 1 = 0 := by decide
  have m22 : Mmat 2 2 = 2 := by decide
  intro n
  induction n with
  | zero =>
    have e0 : (0 : Nat) + 1 = 1 := rfl
    rw [e0, pow_one]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> decide
  | succ n ih =>
    obtain ⟨h10, h11, h12, h20, h21, h22⟩ := ih
    have hpow : Mmat ^ (n + 1 + 1) = Mmat ^ (n + 1) * Mmat := pow_succ _ _
    have hn0 : 2 * (n + 1) = 2 * n + 2 := by omega
    have k1 : 2 * n + 2 + 1 = 2 * n + 3 := by omega
    have k2 : 2 * n + 2 + 2 = 2 * n + 4 := by omega
    have k3 : 2 * n + 2 + 3 = 2 * n + 5 := by omega
    obtain ⟨g1, g2⟩ := fib_steps (2 * n)
    obtain ⟨g3, g4⟩ := fib_steps (2 * n + 2)
    rw [hpow]
    simp only [hn0, k1, k2, k3, Matrix.mul_apply, Fin.sum_univ_three,
      m00, m01, m02, m10, m11, m12, m20, m21, m22, h10, h11, h12, h20, h21, h22]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
    · linear_combination g2 + g1
    · linear_combination -g2
    · linear_combination -g1
    · linear_combination g4 + g3
    · ring
    · linear_combination -g3 - g2

private theorem main_unfolded (k : Nat) (hk : 0 < k) :
    abs (Matrix.det
          (((Mmat ^ k) - 1).submatrix (Fin.succAbove (0 : Fin 3))
            (Fin.succAbove (0 : Fin 3)))) =
      -(Cfun (2 * k - 2) + 1) * Cfun (2 * k) + Cfun (2 * k - 1) ^ 2 := by
  cases k with
  | zero => omega
  | succ n =>
    have hb : 2 * (n + 1) = 2 * n + 2 := by omega
    have e0 : 2 * (n + 1) - 2 = 2 * n := by omega
    have e1 : 2 * (n + 1) - 1 = 2 * n + 1 := by omega
    have ck1 : 2 * n + 2 + 1 = 2 * n + 3 := by omega
    rw [e0, e1, hb]
    have c0 := C_even_all n
    have c1 := C_odd n
    have c2 := C_even_all (n + 1)
    rw [hb] at c2
    rw [ck1] at c2
    rw [c0, c1, c2]
    have hM := Mpow_entries n
    obtain ⟨_, h11, h12, _, h21, h22⟩ := hM
    have s00 : Fin.succAbove (0 : Fin 3) (0 : Fin 2) = 1 := by decide
    have s11 : Fin.succAbove (0 : Fin 3) (1 : Fin 2) = 2 := by decide
    have o11 : (1 : Matrix (Fin 3) (Fin 3) Int) 1 1 = 1 := by decide
    have o12 : (1 : Matrix (Fin 3) (Fin 3) Int) 1 2 = 0 := by decide
    have o21 : (1 : Matrix (Fin 3) (Fin 3) Int) 2 1 = 0 := by decide
    have o22 : (1 : Matrix (Fin 3) (Fin 3) Int) 2 2 = 1 := by decide
    simp only [Matrix.det_fin_two, Matrix.submatrix_apply, s00, s11, Matrix.sub_apply,
      o11, o12, o21, o22, sub_zero, h11, h12, h21, h22]
    obtain ⟨g1, g2⟩ := fib_steps (2 * n)
    have hq : (Nat.fib (2 * n + 1) : Int) ^ 2 -
        Nat.fib (2 * n) * (Nat.fib (2 * n + 2) : Int) = 1 := by
      have h := Int.fib_add_sq_sub_fib_mul_fib_add_two_mul ((2 * n : Nat) : Int) 1
      rw [Int.natAbs_natCast, (even_two_mul n).neg_one_pow, Int.fib_one, one_pow,
        mul_one, mul_one] at h
      exact h
    rw [g2, g1]
    rw [g1] at hq
    refine (abs_eq ?_).2 (Or.inr (by ring))
    -- Cassini reduces the right-hand side to F_{2n} + 3 F_{2n+1} - 2.
    have hF1 : (1 : Int) ≤ Nat.fib (2 * n + 1) := by
      exact_mod_cast Nat.fib_pos.mpr (Nat.succ_pos (2 * n))
    nlinarith only [hq, hF1, Int.natCast_nonneg (Nat.fib (2 * n))]

/-- **Oesper's determinant formula for three-strand weaving knots.** Let $k \ge 1$ be an integer,
let $F_i$ be the Fibonacci numbers ($F_0 = 0$, $F_1 = 1$), let
$C_j = \sum_{i=1}^{j} (-1)^{i+1} F_i$ for $j \ge 0$, and let $M$ be the $3 \times 3$ integer
matrix with rows $(2, -1, 0)$, $(0, 0, 1)$ and $(-1, 0, 2)$. Then the absolute value of the
determinant of the $2 \times 2$ matrix obtained from $M^k - I$ by deleting its first row and
first column equals $-(C_{2k-2} + 1) C_{2k} + C_{2k-1}^2$.

Here $M$ is the base-word matrix of the spiral knot $S(3, k, (1, -1))$, which is the
three-strand weaving knot $W(k, 3)$, and the left-hand side is the determinant of this knot:
the cofactor minors of $M^k - I$ agree up to sign, so taking the absolute value gives the
nonnegative knot determinant.

Source: Seong Ju Kim, Ryan Stees, and Laura Taalman, "Sequences of Spiral
Knot Determinants", Journal of Integer Sequences 19 (2016), Article 16.1.4,
lines 409-412:
https://cs.uwaterloo.ca/journals/JIS/VOL19/Stees/stees4.tex
The formula is attributed to L. Oesper, "p-colorings of weaving knots"
(preprint).
Proves `Wanted` entry `oesper_weaving_three_determinant`.
-/
theorem oesper_weaving_three_determinant (k : Nat) (hk : 0 < k) :
    let C : Nat -> Int := fun j => Finset.sum (Finset.Icc 1 j)
      (fun i => (-1 : Int) ^ (i + 1) * Nat.fib i);
    let M : Matrix (Fin 3) (Fin 3) Int := !![2, -1, 0; 0, 0, 1; -1, 0, 2];
    abs (Matrix.det
          (((M ^ k) - 1).submatrix (Fin.succAbove (0 : Fin 3))
            (Fin.succAbove (0 : Fin 3)))) =
      -(C (2 * k - 2) + 1) * C (2 * k) + C (2 * k - 1) ^ 2 := by
  exact main_unfolded k hk

end MetaMathlibExt
