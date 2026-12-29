/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Card
public import Mathlib.Data.ZMod.Basic
public import Mathlib.Algebra.Order.Field.Rat
import Mathlib.Tactic

/-! # Full rank among uniform binary equation samples -/

@[expose] public section
namespace SampleRank

/-- **Success rate for a square sample in binary coordinates.**
Dimension zero succeeds with certainty. In the product formula for $d$ sampled rows the
factor introduced at dimension $j$ is $1-2^{-j}$. This expression is rational and can be
evaluated without enumerating any matrices.

Source: S. Arora and B. Barak, Computational Complexity: A Modern Approach, 8 January 2007
draft, §20.6.1, pp. 421–422 and Chapter 20 exercises, Exercise 5, p. 431,
<https://theory.cs.princeton.edu/complexity/book.pdf>. This is the classical spanning
probability needed for the sampled equations. -/
def rate : Nat → ℚ
  | 0 => 1
  | d+1 => rate d*(1-1/(2:ℚ)^(d+1))

private def ways (d : Nat) : ℚ := ∏ i : Fin d, ((2:ℚ)^d-2^(i:Nat))
private theorem more (d : Nat) : ways (d+1) = ((2:ℚ)^(d+1)-1)*2^d*ways d := by
  unfold ways; rw [Fin.prod_univ_succ]
  simp only [Fin.val_zero,Fin.val_succ,pow_zero]
  have factor (i : Fin d) : (2:ℚ)^(d+1)-2^(i.val+1) = 2*(2^d-2^i.val) := by ring
  simp only [factor,Finset.prod_mul_distrib,Finset.prod_const,Finset.card_univ,Fintype.card_fin]
  ring

private theorem scaled (d : Nat) : ways d = (2:ℚ)^(d*d)*rate d := by
  induction d with
  | zero => simp [ways,rate]
  | succ d ih =>
    rw [more,ih,rate,show (d+1)*(d+1) = d*d+d+(d+1) by ring,pow_add,pow_add]
    have nz : (2:ℚ)^(d+1) ≠ 0 := by positivity
    field_simp; ring

private theorem lower (d : Nat) : (1/4:ℚ) ≤ rate d := by
  have bound (n : Nat) : 1/4+1/(2*(2:ℚ)^(n+1)) ≤ rate (n+1) := by
    induction n with
    | zero => norm_num [rate]
    | succ n ih =>
      let x : ℚ := 1/(2*2^(n+1))
      have big : (2:ℚ) ≤ 2^(n+1) := by
        rw [pow_succ]; have hn : (1:ℚ) ≤ 2^n := one_le_pow₀ (by norm_num); linarith
      have xpos : 0 ≤ x := by dsimp [x]; positivity
      have small : x ≤ 1/4 := by dsimp [x]; rw [div_le_iff₀ (by positivity)]; linarith
      have rel : (1/4+x)*(1-x) ≤ rate (n+1)*(1-x) := mul_le_mul_of_nonneg_right ih (by linarith)
      have sq := mul_nonneg xpos (sub_nonneg.mpr small)
      change _ ≤ rate (n+1)*(1-1/(2:ℚ)^(n+1+1)); rw [pow_succ (2:ℚ) (n+1)]
      have half : 1/(2*((2:ℚ)^(n+1)*2)) = x/2 := by dsimp [x]; ring
      rw [half,mul_comm ((2:ℚ)^(n+1)) 2]; change _ ≤ rate (n+1)*(1-x); nlinarith
  cases d with
  | zero => norm_num [rate]
  | succ d => exact (le_add_of_nonneg_right (by positivity)).trans (bound d)

/-- **At least one quarter of all square binary samples have independent rows.**
Choose $d$ vectors independently and uniformly in the $d$-dimensional binary space. Their
joint law is uniform on all $2^{d^2}$ tuples. The exact ratio of independent tuples is the
stated product, and is at least one quarter. In coordinates on the orthogonal hyperplane
of a nonzero hidden string this exceeds the one-tenth success required in the exercise.
This calculation does not construct those coordinates or simulate the quantum measurements.

Source: S. Arora and B. Barak, Computational Complexity: A Modern Approach, 8 January 2007
draft, §20.6.1, pp. 421–422 and Chapter 20 exercises, Exercise 5, p. 431,
<https://theory.cs.princeton.edu/complexity/book.pdf>. The exercise asks for a constant
spanning probability. Here the counting theorem for the general linear group gives the exact
rate and a uniform lower bound. -/
theorem success (d : Nat) :
    (Nat.card {v : Fin d → Fin d → ZMod 2 // LinearIndependent (ZMod 2) v} : ℚ) /
      (2:ℚ)^(d*d) = rate d ∧ (1/4:ℚ) ≤ rate d := by
  refine ⟨?_,lower d⟩
  rw [←Nat.card_congr (Matrix.equiv_GL_linearindependent (𝔽 := ZMod 2) d),Matrix.card_GL_field]
  rw [div_eq_iff (by positivity)]; rw [mul_comm]; convert scaled d using 1
  simp only [ZMod.card,Nat.cast_prod,ways]; apply Finset.prod_congr rfl; intro i _
  rw [Nat.cast_sub (Nat.pow_le_pow_right (by decide) i.isLt.le)]; push_cast; rfl

end SampleRank
