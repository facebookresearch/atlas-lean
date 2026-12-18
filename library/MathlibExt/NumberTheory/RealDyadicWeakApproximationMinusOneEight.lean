/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.NumberTheory.Padics.PadicNorm
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-! # An explicit rational sequence approximating two different local targets -/

namespace MetaMathlibExt

/-- **One rational sequence approximates minus one at infinity and eight at two.**
For $r\ge1$, put $b_r=(8-2^r)/(1+2^r)$. Its ordinary absolute error from $-1$ is
$9/(1+2^r)$, and its dyadic absolute error from $8$ is $2^{-r}$. In particular the two
errors are simultaneously less than $1/10$ for all sufficiently large $r$.

Source: W. Stein, [*Algebraic Number Theory, a Computational Approach*](https://wstein.org/books/ant/ant.pdf),
Example 14.3.3, p. 155, gives the sequence and its eventual simultaneous approximation.
The exact errors are derived here. -/
public theorem real_dyadic_weak_approximation_minus_one_eight (r : ℕ) (hr : 0 < r) :
    let b : ℚ := (8 - 2 ^ r) / (1 + 2 ^ r)
    |b + 1| = 9 / (1 + 2 ^ r) ∧ padicNorm 2 (8 - b) = (1 / 2 : ℚ) ^ r ∧
      (7 ≤ r → |b + 1| < 1 / 10 ∧ padicNorm 2 (8 - b) < 1 / 10) := by
  dsimp only
  have realE : (8-(2:ℚ)^r)/(1+2^r)+1=9/(1+2^r) := by field_simp; ring
  have dyE : 8-(8-(2:ℚ)^r)/(1+2^r)=(9*2^r)/(1+2^r) := by field_simp; ring
  have odd : ¬ 2 ∣ 1+2^r := by
    obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hr.ne'; rw [pow_succ]; omega
  have den := (padicNorm.nat_eq_one_iff (p:=2) (1+2^r)).mpr odd
  have nine := (padicNorm.nat_eq_one_iff (p:=2) 9).mpr (by decide)
  have two := padicNorm.padicNorm_p (p:=2) (by decide)
  norm_num only [Nat.cast_add,Nat.cast_pow,Nat.cast_one,Nat.cast_ofNat] at den nine two
  have pw (n : ℕ) : padicNorm 2 ((2:ℚ)^n)=(1/2)^n := by
    induction n with
    | zero => simp
    | succ n ih => rw [pow_succ,padicNorm.mul,ih,two,pow_succ]
  have pos : (0:ℚ)<9/(1+2^r) :=
    div_pos (by norm_num) (add_pos (by norm_num) (pow_pos (by norm_num) _))
  rw [realE,dyE,abs_of_pos pos,padicNorm.div,padicNorm.mul,
    pw,nine,den]
  simp only [one_mul,div_one,one_div,true_and]; intro h
  have le : (2:ℚ)^7 ≤ 2^r := pow_le_pow_right₀ (by decide +kernel) h
  norm_num at le
  constructor
  · rw [div_lt_iff₀ (by positivity)]; linarith
  · rw [inv_pow, inv_lt_comm₀ (by positivity) (by positivity)]; norm_num; linarith

end MetaMathlibExt
