/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.LinearAlgebra.Matrix.Rank
public import Mathlib.LinearAlgebra.Matrix.Block
public import Mathlib.Algebra.Polynomial.Eval.Defs
public import Mathlib.Algebra.Polynomial.Inductions
public import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Tactic

namespace MetaMathlibExt
namespace TernarySections
open Polynomial Matrix
noncomputable section
/-- **The 28 exponent triples.** The triples $(a,b,c)$ with $a\le b\le c\le5$ and $a+b+c$ even;
the main theorem shows that the list has exactly these, each once. -/
public def triples : Fin 28 → Fin 6 × Fin 6 × Fin 6 := ![(0, 0, 0),(0, 0, 2),(0, 0, 4),(0, 1,
    1),(0, 1, 3),(0, 1, 5),(0, 2, 2),(0, 2, 4),(0, 3, 3),(0, 3, 5),(0, 4, 4),(0, 5, 5),(1, 1,
      2),(1, 1, 4),(1, 2, 3),(1, 2, 5),(1, 3, 4),(1, 4, 5),(2, 2, 2),(2, 2, 4),(2, 3, 3),(2,
      3, 5),(2, 4, 4),(2, 5, 5),(3, 3, 4),(3, 4, 5),(4, 4, 4),(4, 5, 5)]
/-- **Truncation bounds.** `bound a` is the largest $r$ with $2^ar^2\le4096$; the main theorem
proves this characterization. -/
public def bound (a : Fin 6) : ℕ := (![64,45,32,22,16,11]:Fin 6 → ℕ) a
/-- **Truncated theta series.** `unary a` is $1+\sum_{1\le r\le\mathrm{bound}\,a}2q^{2^ar^2}$,
the series $\theta_{2^a}$ truncated at degree 4096. -/
public def unary (a : Fin 6) : ℕ[X] := 1 + ∑ j ∈ Finset.range (bound a),
    C 2*X^(2^a.val*(j+1)^2)
/-- **Truncated theta products.** For `triples t` $=(a,b,c)$, the product of `unary a`,
`unary b` and `unary c`. -/
public def triple (t : Fin 28) := let (a,b,c):=triples t; unary a*unary b*unary c
/-- **Coefficient matrices.** `sectionM k n t` is the coefficient of $q^{4^kn}$ in `triple t`,
for $0\le n\le64$. -/
public def sectionM (k : Fin 4) : Matrix (Fin 65) (Fin 28) ℚ := fun n t =>
  ((triple t).coeff (4^k.val*n.val):ℚ)
private def base : ℕ := 4194304
private def value (a : Fin 6) := 1 + ∑ j ∈ Finset.range (bound a),2*base^(2^a.val*(j+1)^2)
private lemma limit (a : Fin 6) (r : ℕ) : 2^a.val*r^2≤4096 ↔ r≤bound a := by
  have h := (by decide +kernel : ∀ a:Fin 6,2^a.val*(bound a)^2≤4096 ∧
    4096<2^a.val*(bound a+1)^2) a
  constructor
  · intro hr; by_contra! lo
    have e:=Nat.mul_le_mul_left (2^a.val) (Nat.pow_le_pow_left (show bound a+1≤r by omega) 2)
    omega
  · intro hr; exact le_trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hr 2)) h.1
private lemma splitEval (p : ℕ[X]) (x : ℕ) : p.eval x=p.coeff 0+x*p.divX.eval x := by
  conv_lhs => rw [←Polynomial.X_mul_divX_add p]
  simp [add_comm]
private lemma digit (p : ℕ[X]) (h : p.eval 1 < base) (n : ℕ) :
    p.coeff n=p.eval base/base^n%base := by
  induction n generalizing p with
  | zero =>
    rw [pow_zero,Nat.div_one,splitEval p base,Nat.add_mul_mod_self_left]
    have hh:=splitEval p 1; simp only [one_mul] at hh; rw [Nat.mod_eq_of_lt (by omega)]
  | succ n ih =>
    have hh:=splitEval p 1; simp only [one_mul] at hh
    have lo : p.coeff 0<base := by omega
    rw [←coeff_divX,ih p.divX (by omega),pow_succ',←Nat.div_div_eq_div_mul]
    conv_rhs => rw [splitEval p base,Nat.add_mul_div_left _ _ (by decide : 0<base),
      Nat.div_eq_of_lt lo,zero_add]
private lemma ev (a : Fin 6) : (unary a).eval base=value a := by simp [unary,value,eval_finsetSum]
private lemma small (t : Fin 28) : (triple t).eval 1<base := by
  unfold triple
  simp only [unary,eval_mul,eval_add,eval_finsetSum,eval_one,eval_C,eval_pow,eval_X,one_pow,mul_one]
  revert t; decide +kernel
private def packed (t : Fin 28) := let (a,b,c):=triples t; value a*value b*value c
private lemma val3 (t : Fin 28) : (triple t).eval base=packed t := by
  simp [triple,packed,eval_mul,ev]
private def tab0At0 : Array ℕ := #[1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1]
private def tab0At1 : Array ℕ := #[6,4,4,2,2,2,2,2,2,2,2,2,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]
private def tab0At2 : Array ℕ := #[12,4,4,4,2,2,0,0,0,0,0,0,4,4,2,2,2,2,0,0,0,0,0,0,0,0,0,0]
private def tab0At3 : Array ℕ := #[8,0,0,8,4,4,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]
private def tab0At4 : Array ℕ := #[6,6,4,6,2,2,6,4,2,2,2,2,6,4,2,2,0,0,6,4,2,2,2,2,0,0,0,0]
private def tab0At5 : Array ℕ := #[24,16,8,8,0,0,8,4,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]
private def tab0At6 : Array ℕ := #[24,8,0,8,4,4,0,0,0,0,0,0,8,0,4,4,0,0,0,0,0,0,0,0,0,0,0,0]
private def tab0At7 : Array ℕ := #[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]
private def tab0At8 : Array ℕ := #[12,12,4,12,4,2,12,4,4,2,0,0,12,4,4,2,4,2,12,4,4,2,0,0,4,2,0,0]
private def tab0At9 : Array ℕ := #[30,20,4,10,10,6,10,2,10,6,2,2,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]
private def tab0At10 : Array ℕ := #[24,8,8,8,4,0,0,0,0,0,0,0,8,8,4,0,4,0,0,0,0,0,0,0,0,0,0,0]
private def tab0At11 : Array ℕ := #[24,0,0,24,12,4,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]
private def tab0At12 : Array ℕ := #[8,8,0,8,8,4,8,0,8,4,0,0,8,0,8,4,0,0,8,0,8,4,0,0,0,0,0,0]
private def tab0At13 : Array ℕ := #[24,16,8,8,0,0,8,4,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]
private def tab0At14 : Array ℕ := #[48,16,0,16,8,0,0,0,0,0,0,0,16,0,8,0,0,0,0,0,0,0,0,0,0,0,0,0]
private def tab0At15 : Array ℕ := #[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]
private def tab0At16 : Array ℕ := #[6,6,6,6,6,2,6,6,6,2,6,2,6,6,6,2,6,2,6,6,6,2,6,2,6,2,6,2]
private def tab0At17 : Array ℕ := #[48,32,16,16,16,4,16,8,16,4,8,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]
private def tab0At18 : Array ℕ := #[36,12,12,12,6,6,0,0,0,0,0,0,12,12,6,6,6,6,0,0,0,0,0,0,0,0,0,0]
private def tab0At19 : Array ℕ := #[24,0,0,24,12,4,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]
private def tab0At20 : Array ℕ := #[24,24,16,24,8,0,24,16,8,0,8,0,24,16,8,0,0,0,24,16,8,0,8,0,
    0,0,0,0]
private def tab0At21 : Array ℕ := #[48,32,16,16,0,0,16,8,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]
private def tab0At22 : Array ℕ := #[24,8,0,8,4,4,0,0,0,0,0,0,8,0,4,4,0,0,0,0,0,0,0,0,0,0,0,0]
private def tab0At23 : Array ℕ := #[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]
private def tab0At24 : Array ℕ := #[24,24,8,24,8,4,24,8,8,4,0,0,24,8,8,4,8,4,24,8,8,4,0,0,8,4,0,0]
private def tab0At25 : Array ℕ := #[30,20,20,10,10,2,10,10,10,2,10,2,0,0,0,0,0,0,0,0,0,0,0,0,
    0,0,0,0]
private def tab0At26 : Array ℕ := #[72,24,24,24,12,0,0,0,0,0,0,0,24,24,12,0,12,0,0,0,0,0,0,0,
    0,0,0,0]
private def tab0At27 : Array ℕ := #[32,0,0,32,16,8,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]
private def tab0At28 : Array ℕ := #[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]
private def tab0At29 : Array ℕ := #[72,48,24,24,0,0,24,12,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]
private def tab0At30 : Array ℕ := #[48,16,0,16,8,0,0,0,0,0,0,0,16,0,8,0,0,0,0,0,0,0,0,0,0,0,0,0]
private def tab0At31 : Array ℕ := #[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]
private def tab0At32 : Array ℕ := #[12,12,12,12,12,4,12,12,12,4,12,4,12,12,12,4,12,4,12,12,12,
    4,12,4,12,4,12,4]
private def tab0At33 : Array ℕ := #[48,32,16,16,16,12,16,8,16,12,8,8,0,0,0,0,0,0,0,0,0,0,0,0,
    0,0,0,0]
private def tab0At34 : Array ℕ := #[48,16,16,16,8,8,0,0,0,0,0,0,16,16,8,8,8,8,0,0,0,0,0,0,0,0,0,0]
private def tab0At35 : Array ℕ := #[48,0,0,48,24,8,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]
private def tab0At36 : Array ℕ := #[30,30,20,30,10,10,30,20,10,10,10,10,30,20,10,10,0,0,30,20,
    10,10,10,10,0,0,0,0]
private def tab0At37 : Array ℕ := #[24,16,8,8,0,0,8,4,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]
private def tab0At38 : Array ℕ := #[72,24,0,24,12,12,0,0,0,0,0,0,24,0,12,12,0,0,0,0,0,0,0,0,0,0,0,0]
private def tab0At39 : Array ℕ := #[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]
private def tab0At40 : Array ℕ := #[24,24,8,24,8,4,24,8,8,4,0,0,24,8,8,4,8,4,24,8,8,4,0,0,8,4,0,0]
private def tab0At41 : Array ℕ := #[96,64,32,32,32,16,32,16,32,16,16,8,0,0,0,0,0,0,0,0,0,0,0,
    0,0,0,0,0]
private def tab0At42 : Array ℕ := #[48,16,16,16,8,0,0,0,0,0,0,0,16,16,8,0,8,0,0,0,0,0,0,0,0,0,0,0]
private def tab0At43 : Array ℕ := #[24,0,0,24,12,12,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]
private def tab0At44 : Array ℕ := #[24,24,0,24,24,12,24,0,24,12,0,0,24,0,24,12,0,0,24,0,24,12,
    0,0,0,0,0,0]
private def tab0At45 : Array ℕ := #[72,48,24,24,0,0,24,12,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]
private def tab0At46 : Array ℕ := #[48,16,0,16,8,0,0,0,0,0,0,0,16,0,8,0,0,0,0,0,0,0,0,0,0,0,0,0]
private def tab0At47 : Array ℕ := #[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]
private def tab0At48 : Array ℕ := #[8,8,8,8,8,8,8,8,8,8,8,8,8,8,8,8,8,8,8,8,8,8,8,8,8,8,8,8]
private def tab0At49 : Array ℕ := #[54,36,4,18,18,10,18,2,18,10,2,2,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]
private def tab0At50 : Array ℕ := #[84,28,28,28,14,14,0,0,0,0,0,0,28,28,14,14,14,14,0,0,0,0,0,
    0,0,0,0,0]
private def tab0At51 : Array ℕ := #[48,0,0,48,24,16,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]
private def tab0At52 : Array ℕ := #[24,24,16,24,8,0,24,16,8,0,8,0,24,16,8,0,0,0,24,16,8,0,8,0,
    0,0,0,0]
private def tab0At53 : Array ℕ := #[72,48,24,24,0,0,24,12,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]
private def tab0At54 : Array ℕ := #[96,32,0,32,16,16,0,0,0,0,0,0,32,0,16,16,0,0,0,0,0,0,0,0,0,0,0,0]
private def tab0At55 : Array ℕ := #[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]
private def tab0At56 : Array ℕ := #[48,48,16,48,16,8,48,16,16,8,0,0,48,16,16,8,16,8,48,16,16,
    8,0,0,16,8,0,0]
private def tab0At57 : Array ℕ := #[48,32,16,16,16,12,16,8,16,12,8,8,0,0,0,0,0,0,0,0,0,0,0,0,
    0,0,0,0]
private def tab0At58 : Array ℕ := #[24,8,8,8,4,0,0,0,0,0,0,0,8,8,4,0,4,0,0,0,0,0,0,0,0,0,0,0]
private def tab0At59 : Array ℕ := #[72,0,0,72,36,20,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]
private def tab0At60 : Array ℕ := #[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]
private def tab0At61 : Array ℕ := #[72,48,24,24,0,0,24,12,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]
private def tab0At62 : Array ℕ := #[96,32,0,32,16,0,0,0,0,0,0,0,32,0,16,0,0,0,0,0,0,0,0,0,0,0,0,0]
private def tab0At63 : Array ℕ := #[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]
private def tab0At64 : Array ℕ := #[6,6,6,6,6,6,6,6,6,6,6,6,6,6,6,6,6,6,6,6,6,6,6,6,6,6,6,6]
private def tab0 : Matrix (Fin 65) (Fin 28) ℕ := fun i j =>
  ((#[tab0At0,tab0At1,tab0At2,tab0At3,tab0At4,tab0At5,tab0At6,tab0At7,tab0At8,tab0At9,
    tab0At10,tab0At11,tab0At12,tab0At13,tab0At14,tab0At15,tab0At16,tab0At17,tab0At18,
    tab0At19,tab0At20,tab0At21,tab0At22,tab0At23,tab0At24,tab0At25,tab0At26,tab0At27,
    tab0At28,tab0At29,tab0At30,tab0At31,tab0At32,tab0At33,tab0At34,tab0At35,tab0At36,
    tab0At37,tab0At38,tab0At39,tab0At40,tab0At41,tab0At42,tab0At43,tab0At44,tab0At45,
    tab0At46,tab0At47,tab0At48,tab0At49,tab0At50,tab0At51,tab0At52,tab0At53,tab0At54,
    tab0At55,tab0At56,tab0At57,tab0At58,tab0At59,tab0At60,tab0At61,tab0At62,tab0At63,
    tab0At64] : Array (Array ℕ))[i.val]!).getD j.val 0
private def tab1At0 : Array ℕ := #[1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1]
private def tab1At1 : Array ℕ := #[6,6,4,6,2,2,6,4,2,2,2,2,6,4,2,2,0,0,6,4,2,2,2,2,0,0,0,0]
private def tab1At2 : Array ℕ := #[12,12,4,12,4,2,12,4,4,2,0,0,12,4,4,2,4,2,12,4,4,2,0,0,4,2,0,0]
private def tab1At3 : Array ℕ := #[8,8,0,8,8,4,8,0,8,4,0,0,8,0,8,4,0,0,8,0,8,4,0,0,0,0,0,0]
private def tab1At4 : Array ℕ := #[6,6,6,6,6,2,6,6,6,2,6,2,6,6,6,2,6,2,6,6,6,2,6,2,6,2,6,2]
private def tab1At5 : Array ℕ := #[24,24,16,24,8,0,24,16,8,0,8,0,24,16,8,0,0,0,24,16,8,0,8,0,
    0,0,0,0]
private def tab1At6 : Array ℕ := #[24,24,8,24,8,4,24,8,8,4,0,0,24,8,8,4,8,4,24,8,8,4,0,0,8,4,0,0]
private def tab1At7 : Array ℕ := #[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]
private def tab1At8 : Array ℕ := #[12,12,12,12,12,4,12,12,12,4,12,4,12,12,12,4,12,4,12,12,12,
    4,12,4,12,4,12,4]
private def tab1At9 : Array ℕ := #[30,30,20,30,10,10,30,20,10,10,10,10,30,20,10,10,0,0,30,20,
    10,10,10,10,0,0,0,0]
private def tab1At10 : Array ℕ := #[24,24,8,24,8,4,24,8,8,4,0,0,24,8,8,4,8,4,24,8,8,4,0,0,8,4,0,0]
private def tab1At11 : Array ℕ := #[24,24,0,24,24,12,24,0,24,12,0,0,24,0,24,12,0,0,24,0,24,12,
    0,0,0,0,0,0]
private def tab1At12 : Array ℕ := #[8,8,8,8,8,8,8,8,8,8,8,8,8,8,8,8,8,8,8,8,8,8,8,8,8,8,8,8]
private def tab1At13 : Array ℕ := #[24,24,16,24,8,0,24,16,8,0,8,0,24,16,8,0,0,0,24,16,8,0,8,0,
    0,0,0,0]
private def tab1At14 : Array ℕ := #[48,48,16,48,16,8,48,16,16,8,0,0,48,16,16,8,16,8,48,16,16,
    8,0,0,16,8,0,0]
private def tab1At15 : Array ℕ := #[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]
private def tab1At16 : Array ℕ := #[6,6,6,6,6,6,6,6,6,6,6,6,6,6,6,6,6,6,6,6,6,6,6,6,6,6,6,6]
private def tab1At17 : Array ℕ := #[48,48,32,48,16,16,48,32,16,16,16,16,48,32,16,16,0,0,48,32,
    16,16,16,16,0,0,0,0]
private def tab1At18 : Array ℕ := #[36,36,12,36,12,6,36,12,12,6,0,0,36,12,12,6,12,6,36,12,12,
    6,0,0,12,6,0,0]
private def tab1At19 : Array ℕ := #[24,24,0,24,24,12,24,0,24,12,0,0,24,0,24,12,0,0,24,0,24,12,
    0,0,0,0,0,0]
private def tab1At20 : Array ℕ := #[24,24,24,24,24,8,24,24,24,8,24,8,24,24,24,8,24,8,24,24,24,
    8,24,8,24,8,24,8]
private def tab1At21 : Array ℕ := #[48,48,32,48,16,0,48,32,16,0,16,0,48,32,16,0,0,0,48,32,16,
    0,16,0,0,0,0,0]
private def tab1At22 : Array ℕ := #[24,24,8,24,8,4,24,8,8,4,0,0,24,8,8,4,8,4,24,8,8,4,0,0,8,4,0,0]
private def tab1At23 : Array ℕ := #[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]
private def tab1At24 : Array ℕ := #[24,24,24,24,24,8,24,24,24,8,24,8,24,24,24,8,24,8,24,24,24,
    8,24,8,24,8,24,8]
private def tab1At25 : Array ℕ := #[30,30,20,30,10,10,30,20,10,10,10,10,30,20,10,10,0,0,30,20,
    10,10,10,10,0,0,0,0]
private def tab1At26 : Array ℕ := #[72,72,24,72,24,12,72,24,24,12,0,0,72,24,24,12,24,12,72,24,
    24,12,0,0,24,12,0,0]
private def tab1At27 : Array ℕ := #[32,32,0,32,32,16,32,0,32,16,0,0,32,0,32,16,0,0,32,0,32,16,
    0,0,0,0,0,0]
private def tab1At28 : Array ℕ := #[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]
private def tab1At29 : Array ℕ := #[72,72,48,72,24,0,72,48,24,0,24,0,72,48,24,0,0,0,72,48,24,
    0,24,0,0,0,0,0]
private def tab1At30 : Array ℕ := #[48,48,16,48,16,8,48,16,16,8,0,0,48,16,16,8,16,8,48,16,16,
    8,0,0,16,8,0,0]
private def tab1At31 : Array ℕ := #[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]
private def tab1At32 : Array ℕ := #[12,12,12,12,12,12,12,12,12,12,12,12,12,12,12,12,12,12,12,
    12,12,12,12,12,12,12,12,12]
private def tab1At33 : Array ℕ := #[48,48,32,48,16,16,48,32,16,16,16,16,48,32,16,16,0,0,48,32,
    16,16,16,16,0,0,0,0]
private def tab1At34 : Array ℕ := #[48,48,16,48,16,8,48,16,16,8,0,0,48,16,16,8,16,8,48,16,16,
    8,0,0,16,8,0,0]
private def tab1At35 : Array ℕ := #[48,48,0,48,48,24,48,0,48,24,0,0,48,0,48,24,0,0,48,0,48,24,
    0,0,0,0,0,0]
private def tab1At36 : Array ℕ := #[30,30,30,30,30,10,30,30,30,10,30,10,30,30,30,10,30,10,30,
    30,30,10,30,10,30,10,30,10]
private def tab1At37 : Array ℕ := #[24,24,16,24,8,0,24,16,8,0,8,0,24,16,8,0,0,0,24,16,8,0,8,0,
    0,0,0,0]
private def tab1At38 : Array ℕ := #[72,72,24,72,24,12,72,24,24,12,0,0,72,24,24,12,24,12,72,24,
    24,12,0,0,24,12,0,0]
private def tab1At39 : Array ℕ := #[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]
private def tab1At40 : Array ℕ := #[24,24,24,24,24,8,24,24,24,8,24,8,24,24,24,8,24,8,24,24,24,
    8,24,8,24,8,24,8]
private def tab1At41 : Array ℕ := #[96,96,64,96,32,32,96,64,32,32,32,32,96,64,32,32,0,0,96,64,
    32,32,32,32,0,0,0,0]
private def tab1At42 : Array ℕ := #[48,48,16,48,16,8,48,16,16,8,0,0,48,16,16,8,16,8,48,16,16,
    8,0,0,16,8,0,0]
private def tab1At43 : Array ℕ := #[24,24,0,24,24,12,24,0,24,12,0,0,24,0,24,12,0,0,24,0,24,12,
    0,0,0,0,0,0]
private def tab1At44 : Array ℕ := #[24,24,24,24,24,24,24,24,24,24,24,24,24,24,24,24,24,24,24,
    24,24,24,24,24,24,24,24,24]
private def tab1At45 : Array ℕ := #[72,72,48,72,24,0,72,48,24,0,24,0,72,48,24,0,0,0,72,48,24,
    0,24,0,0,0,0,0]
private def tab1At46 : Array ℕ := #[48,48,16,48,16,8,48,16,16,8,0,0,48,16,16,8,16,8,48,16,16,
    8,0,0,16,8,0,0]
private def tab1At47 : Array ℕ := #[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]
private def tab1At48 : Array ℕ := #[8,8,8,8,8,8,8,8,8,8,8,8,8,8,8,8,8,8,8,8,8,8,8,8,8,8,8,8]
private def tab1At49 : Array ℕ := #[54,54,36,54,18,18,54,36,18,18,18,18,54,36,18,18,0,0,54,36,
    18,18,18,18,0,0,0,0]
private def tab1At50 : Array ℕ := #[84,84,28,84,28,14,84,28,28,14,0,0,84,28,28,14,28,14,84,28,
    28,14,0,0,28,14,0,0]
private def tab1At51 : Array ℕ := #[48,48,0,48,48,24,48,0,48,24,0,0,48,0,48,24,0,0,48,0,48,24,
    0,0,0,0,0,0]
private def tab1At52 : Array ℕ := #[24,24,24,24,24,8,24,24,24,8,24,8,24,24,24,8,24,8,24,24,24,
    8,24,8,24,8,24,8]
private def tab1At53 : Array ℕ := #[72,72,48,72,24,0,72,48,24,0,24,0,72,48,24,0,0,0,72,48,24,
    0,24,0,0,0,0,0]
private def tab1At54 : Array ℕ := #[96,96,32,96,32,16,96,32,32,16,0,0,96,32,32,16,32,16,96,32,
    32,16,0,0,32,16,0,0]
private def tab1At55 : Array ℕ := #[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]
private def tab1At56 : Array ℕ := #[48,48,48,48,48,16,48,48,48,16,48,16,48,48,48,16,48,16,48,
    48,48,16,48,16,48,16,48,16]
private def tab1At57 : Array ℕ := #[48,48,32,48,16,16,48,32,16,16,16,16,48,32,16,16,0,0,48,32,
    16,16,16,16,0,0,0,0]
private def tab1At58 : Array ℕ := #[24,24,8,24,8,4,24,8,8,4,0,0,24,8,8,4,8,4,24,8,8,4,0,0,8,4,0,0]
private def tab1At59 : Array ℕ := #[72,72,0,72,72,36,72,0,72,36,0,0,72,0,72,36,0,0,72,0,72,36,
    0,0,0,0,0,0]
private def tab1At60 : Array ℕ := #[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]
private def tab1At61 : Array ℕ := #[72,72,48,72,24,0,72,48,24,0,24,0,72,48,24,0,0,0,72,48,24,
    0,24,0,0,0,0,0]
private def tab1At62 : Array ℕ := #[96,96,32,96,32,16,96,32,32,16,0,0,96,32,32,16,32,16,96,32,
    32,16,0,0,32,16,0,0]
private def tab1At63 : Array ℕ := #[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]
private def tab1At64 : Array ℕ := #[6,6,6,6,6,6,6,6,6,6,6,6,6,6,6,6,6,6,6,6,6,6,6,6,6,6,6,6]
private def tab1 : Matrix (Fin 65) (Fin 28) ℕ := fun i j =>
  ((#[tab1At0,tab1At1,tab1At2,tab1At3,tab1At4,tab1At5,tab1At6,tab1At7,tab1At8,tab1At9,
    tab1At10,tab1At11,tab1At12,tab1At13,tab1At14,tab1At15,tab1At16,tab1At17,tab1At18,
    tab1At19,tab1At20,tab1At21,tab1At22,tab1At23,tab1At24,tab1At25,tab1At26,tab1At27,
    tab1At28,tab1At29,tab1At30,tab1At31,tab1At32,tab1At33,tab1At34,tab1At35,tab1At36,
    tab1At37,tab1At38,tab1At39,tab1At40,tab1At41,tab1At42,tab1At43,tab1At44,tab1At45,
    tab1At46,tab1At47,tab1At48,tab1At49,tab1At50,tab1At51,tab1At52,tab1At53,tab1At54,
    tab1At55,tab1At56,tab1At57,tab1At58,tab1At59,tab1At60,tab1At61,tab1At62,tab1At63,
    tab1At64] : Array (Array ℕ))[i.val]!).getD j.val 0
private def tab2At0 : Array ℕ := #[1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1]
private def tab2At1 : Array ℕ := #[6,6,6,6,6,2,6,6,6,2,6,2,6,6,6,2,6,2,6,6,6,2,6,2,6,2,6,2]
private def tab2At2 : Array ℕ := #[12,12,12,12,12,4,12,12,12,4,12,4,12,12,12,4,12,4,12,12,12,
    4,12,4,12,4,12,4]
private def tab2At3 : Array ℕ := #[8,8,8,8,8,8,8,8,8,8,8,8,8,8,8,8,8,8,8,8,8,8,8,8,8,8,8,8]
private def tab2At4 : Array ℕ := #[6,6,6,6,6,6,6,6,6,6,6,6,6,6,6,6,6,6,6,6,6,6,6,6,6,6,6,6]
private def tab2At5 : Array ℕ := #[24,24,24,24,24,8,24,24,24,8,24,8,24,24,24,8,24,8,24,24,24,
    8,24,8,24,8,24,8]
private def tab2At6 : Array ℕ := #[24,24,24,24,24,8,24,24,24,8,24,8,24,24,24,8,24,8,24,24,24,
    8,24,8,24,8,24,8]
private def tab2At7 : Array ℕ := #[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]
private def tab2At8 : Array ℕ := #[12,12,12,12,12,12,12,12,12,12,12,12,12,12,12,12,12,12,12,
    12,12,12,12,12,12,12,12,12]
private def tab2At9 : Array ℕ := #[30,30,30,30,30,10,30,30,30,10,30,10,30,30,30,10,30,10,30,
    30,30,10,30,10,30,10,30,10]
private def tab2At10 : Array ℕ := #[24,24,24,24,24,8,24,24,24,8,24,8,24,24,24,8,24,8,24,24,24,
    8,24,8,24,8,24,8]
private def tab2At11 : Array ℕ := #[24,24,24,24,24,24,24,24,24,24,24,24,24,24,24,24,24,24,24,
    24,24,24,24,24,24,24,24,24]
private def tab2At12 : Array ℕ := #[8,8,8,8,8,8,8,8,8,8,8,8,8,8,8,8,8,8,8,8,8,8,8,8,8,8,8,8]
private def tab2At13 : Array ℕ := #[24,24,24,24,24,8,24,24,24,8,24,8,24,24,24,8,24,8,24,24,24,
    8,24,8,24,8,24,8]
private def tab2At14 : Array ℕ := #[48,48,48,48,48,16,48,48,48,16,48,16,48,48,48,16,48,16,48,
    48,48,16,48,16,48,16,48,16]
private def tab2At15 : Array ℕ := #[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]
private def tab2At16 : Array ℕ := #[6,6,6,6,6,6,6,6,6,6,6,6,6,6,6,6,6,6,6,6,6,6,6,6,6,6,6,6]
private def tab2At17 : Array ℕ := #[48,48,48,48,48,16,48,48,48,16,48,16,48,48,48,16,48,16,48,
    48,48,16,48,16,48,16,48,16]
private def tab2At18 : Array ℕ := #[36,36,36,36,36,12,36,36,36,12,36,12,36,36,36,12,36,12,36,
    36,36,12,36,12,36,12,36,12]
private def tab2At19 : Array ℕ := #[24,24,24,24,24,24,24,24,24,24,24,24,24,24,24,24,24,24,24,
    24,24,24,24,24,24,24,24,24]
private def tab2At20 : Array ℕ := #[24,24,24,24,24,24,24,24,24,24,24,24,24,24,24,24,24,24,24,
    24,24,24,24,24,24,24,24,24]
private def tab2At21 : Array ℕ := #[48,48,48,48,48,16,48,48,48,16,48,16,48,48,48,16,48,16,48,
    48,48,16,48,16,48,16,48,16]
private def tab2At22 : Array ℕ := #[24,24,24,24,24,8,24,24,24,8,24,8,24,24,24,8,24,8,24,24,24,
    8,24,8,24,8,24,8]
private def tab2At23 : Array ℕ := #[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]
private def tab2At24 : Array ℕ := #[24,24,24,24,24,24,24,24,24,24,24,24,24,24,24,24,24,24,24,
    24,24,24,24,24,24,24,24,24]
private def tab2At25 : Array ℕ := #[30,30,30,30,30,10,30,30,30,10,30,10,30,30,30,10,30,10,30,
    30,30,10,30,10,30,10,30,10]
private def tab2At26 : Array ℕ := #[72,72,72,72,72,24,72,72,72,24,72,24,72,72,72,24,72,24,72,
    72,72,24,72,24,72,24,72,24]
private def tab2At27 : Array ℕ := #[32,32,32,32,32,32,32,32,32,32,32,32,32,32,32,32,32,32,32,
    32,32,32,32,32,32,32,32,32]
private def tab2At28 : Array ℕ := #[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]
private def tab2At29 : Array ℕ := #[72,72,72,72,72,24,72,72,72,24,72,24,72,72,72,24,72,24,72,
    72,72,24,72,24,72,24,72,24]
private def tab2At30 : Array ℕ := #[48,48,48,48,48,16,48,48,48,16,48,16,48,48,48,16,48,16,48,
    48,48,16,48,16,48,16,48,16]
private def tab2At31 : Array ℕ := #[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]
private def tab2At32 : Array ℕ := #[12,12,12,12,12,12,12,12,12,12,12,12,12,12,12,12,12,12,12,
    12,12,12,12,12,12,12,12,12]
private def tab2At33 : Array ℕ := #[48,48,48,48,48,16,48,48,48,16,48,16,48,48,48,16,48,16,48,
    48,48,16,48,16,48,16,48,16]
private def tab2At34 : Array ℕ := #[48,48,48,48,48,16,48,48,48,16,48,16,48,48,48,16,48,16,48,
    48,48,16,48,16,48,16,48,16]
private def tab2At35 : Array ℕ := #[48,48,48,48,48,48,48,48,48,48,48,48,48,48,48,48,48,48,48,
    48,48,48,48,48,48,48,48,48]
private def tab2At36 : Array ℕ := #[30,30,30,30,30,30,30,30,30,30,30,30,30,30,30,30,30,30,30,
    30,30,30,30,30,30,30,30,30]
private def tab2At37 : Array ℕ := #[24,24,24,24,24,8,24,24,24,8,24,8,24,24,24,8,24,8,24,24,24,
    8,24,8,24,8,24,8]
private def tab2At38 : Array ℕ := #[72,72,72,72,72,24,72,72,72,24,72,24,72,72,72,24,72,24,72,
    72,72,24,72,24,72,24,72,24]
private def tab2At39 : Array ℕ := #[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]
private def tab2At40 : Array ℕ := #[24,24,24,24,24,24,24,24,24,24,24,24,24,24,24,24,24,24,24,
    24,24,24,24,24,24,24,24,24]
private def tab2At41 : Array ℕ := #[96,96,96,96,96,32,96,96,96,32,96,32,96,96,96,32,96,32,96,
    96,96,32,96,32,96,32,96,32]
private def tab2At42 : Array ℕ := #[48,48,48,48,48,16,48,48,48,16,48,16,48,48,48,16,48,16,48,
    48,48,16,48,16,48,16,48,16]
private def tab2At43 : Array ℕ := #[24,24,24,24,24,24,24,24,24,24,24,24,24,24,24,24,24,24,24,
    24,24,24,24,24,24,24,24,24]
private def tab2At44 : Array ℕ := #[24,24,24,24,24,24,24,24,24,24,24,24,24,24,24,24,24,24,24,
    24,24,24,24,24,24,24,24,24]
private def tab2At45 : Array ℕ := #[72,72,72,72,72,24,72,72,72,24,72,24,72,72,72,24,72,24,72,
    72,72,24,72,24,72,24,72,24]
private def tab2At46 : Array ℕ := #[48,48,48,48,48,16,48,48,48,16,48,16,48,48,48,16,48,16,48,
    48,48,16,48,16,48,16,48,16]
private def tab2At47 : Array ℕ := #[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]
private def tab2At48 : Array ℕ := #[8,8,8,8,8,8,8,8,8,8,8,8,8,8,8,8,8,8,8,8,8,8,8,8,8,8,8,8]
private def tab2At49 : Array ℕ := #[54,54,54,54,54,18,54,54,54,18,54,18,54,54,54,18,54,18,54,
    54,54,18,54,18,54,18,54,18]
private def tab2At50 : Array ℕ := #[84,84,84,84,84,28,84,84,84,28,84,28,84,84,84,28,84,28,84,
    84,84,28,84,28,84,28,84,28]
private def tab2At51 : Array ℕ := #[48,48,48,48,48,48,48,48,48,48,48,48,48,48,48,48,48,48,48,
    48,48,48,48,48,48,48,48,48]
private def tab2At52 : Array ℕ := #[24,24,24,24,24,24,24,24,24,24,24,24,24,24,24,24,24,24,24,
    24,24,24,24,24,24,24,24,24]
private def tab2At53 : Array ℕ := #[72,72,72,72,72,24,72,72,72,24,72,24,72,72,72,24,72,24,72,
    72,72,24,72,24,72,24,72,24]
private def tab2At54 : Array ℕ := #[96,96,96,96,96,32,96,96,96,32,96,32,96,96,96,32,96,32,96,
    96,96,32,96,32,96,32,96,32]
private def tab2At55 : Array ℕ := #[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]
private def tab2At56 : Array ℕ := #[48,48,48,48,48,48,48,48,48,48,48,48,48,48,48,48,48,48,48,
    48,48,48,48,48,48,48,48,48]
private def tab2At57 : Array ℕ := #[48,48,48,48,48,16,48,48,48,16,48,16,48,48,48,16,48,16,48,
    48,48,16,48,16,48,16,48,16]
private def tab2At58 : Array ℕ := #[24,24,24,24,24,8,24,24,24,8,24,8,24,24,24,8,24,8,24,24,24,
    8,24,8,24,8,24,8]
private def tab2At59 : Array ℕ := #[72,72,72,72,72,72,72,72,72,72,72,72,72,72,72,72,72,72,72,
    72,72,72,72,72,72,72,72,72]
private def tab2At60 : Array ℕ := #[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]
private def tab2At61 : Array ℕ := #[72,72,72,72,72,24,72,72,72,24,72,24,72,72,72,24,72,24,72,
    72,72,24,72,24,72,24,72,24]
private def tab2At62 : Array ℕ := #[96,96,96,96,96,32,96,96,96,32,96,32,96,96,96,32,96,32,96,
    96,96,32,96,32,96,32,96,32]
private def tab2At63 : Array ℕ := #[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]
private def tab2At64 : Array ℕ := #[6,6,6,6,6,6,6,6,6,6,6,6,6,6,6,6,6,6,6,6,6,6,6,6,6,6,6,6]
private def tab2 : Matrix (Fin 65) (Fin 28) ℕ := fun i j =>
  ((#[tab2At0,tab2At1,tab2At2,tab2At3,tab2At4,tab2At5,tab2At6,tab2At7,tab2At8,tab2At9,
    tab2At10,tab2At11,tab2At12,tab2At13,tab2At14,tab2At15,tab2At16,tab2At17,tab2At18,
    tab2At19,tab2At20,tab2At21,tab2At22,tab2At23,tab2At24,tab2At25,tab2At26,tab2At27,
    tab2At28,tab2At29,tab2At30,tab2At31,tab2At32,tab2At33,tab2At34,tab2At35,tab2At36,
    tab2At37,tab2At38,tab2At39,tab2At40,tab2At41,tab2At42,tab2At43,tab2At44,tab2At45,
    tab2At46,tab2At47,tab2At48,tab2At49,tab2At50,tab2At51,tab2At52,tab2At53,tab2At54,
    tab2At55,tab2At56,tab2At57,tab2At58,tab2At59,tab2At60,tab2At61,tab2At62,tab2At63,
    tab2At64] : Array (Array ℕ))[i.val]!).getD j.val 0
private def tab3At0 : Array ℕ := #[1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1]
private def tab3At1 : Array ℕ := #[6,6,6,6,6,6,6,6,6,6,6,6,6,6,6,6,6,6,6,6,6,6,6,6,6,6,6,6]
private def tab3At2 : Array ℕ := #[12,12,12,12,12,12,12,12,12,12,12,12,12,12,12,12,12,12,12,
    12,12,12,12,12,12,12,12,12]
private def tab3At3 : Array ℕ := #[8,8,8,8,8,8,8,8,8,8,8,8,8,8,8,8,8,8,8,8,8,8,8,8,8,8,8,8]
private def tab3At4 : Array ℕ := #[6,6,6,6,6,6,6,6,6,6,6,6,6,6,6,6,6,6,6,6,6,6,6,6,6,6,6,6]
private def tab3At5 : Array ℕ := #[24,24,24,24,24,24,24,24,24,24,24,24,24,24,24,24,24,24,24,
    24,24,24,24,24,24,24,24,24]
private def tab3At6 : Array ℕ := #[24,24,24,24,24,24,24,24,24,24,24,24,24,24,24,24,24,24,24,
    24,24,24,24,24,24,24,24,24]
private def tab3At7 : Array ℕ := #[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]
private def tab3At8 : Array ℕ := #[12,12,12,12,12,12,12,12,12,12,12,12,12,12,12,12,12,12,12,
    12,12,12,12,12,12,12,12,12]
private def tab3At9 : Array ℕ := #[30,30,30,30,30,30,30,30,30,30,30,30,30,30,30,30,30,30,30,
    30,30,30,30,30,30,30,30,30]
private def tab3At10 : Array ℕ := #[24,24,24,24,24,24,24,24,24,24,24,24,24,24,24,24,24,24,24,
    24,24,24,24,24,24,24,24,24]
private def tab3At11 : Array ℕ := #[24,24,24,24,24,24,24,24,24,24,24,24,24,24,24,24,24,24,24,
    24,24,24,24,24,24,24,24,24]
private def tab3At12 : Array ℕ := #[8,8,8,8,8,8,8,8,8,8,8,8,8,8,8,8,8,8,8,8,8,8,8,8,8,8,8,8]
private def tab3At13 : Array ℕ := #[24,24,24,24,24,24,24,24,24,24,24,24,24,24,24,24,24,24,24,
    24,24,24,24,24,24,24,24,24]
private def tab3At14 : Array ℕ := #[48,48,48,48,48,48,48,48,48,48,48,48,48,48,48,48,48,48,48,
    48,48,48,48,48,48,48,48,48]
private def tab3At15 : Array ℕ := #[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]
private def tab3At16 : Array ℕ := #[6,6,6,6,6,6,6,6,6,6,6,6,6,6,6,6,6,6,6,6,6,6,6,6,6,6,6,6]
private def tab3At17 : Array ℕ := #[48,48,48,48,48,48,48,48,48,48,48,48,48,48,48,48,48,48,48,
    48,48,48,48,48,48,48,48,48]
private def tab3At18 : Array ℕ := #[36,36,36,36,36,36,36,36,36,36,36,36,36,36,36,36,36,36,36,
    36,36,36,36,36,36,36,36,36]
private def tab3At19 : Array ℕ := #[24,24,24,24,24,24,24,24,24,24,24,24,24,24,24,24,24,24,24,
    24,24,24,24,24,24,24,24,24]
private def tab3At20 : Array ℕ := #[24,24,24,24,24,24,24,24,24,24,24,24,24,24,24,24,24,24,24,
    24,24,24,24,24,24,24,24,24]
private def tab3At21 : Array ℕ := #[48,48,48,48,48,48,48,48,48,48,48,48,48,48,48,48,48,48,48,
    48,48,48,48,48,48,48,48,48]
private def tab3At22 : Array ℕ := #[24,24,24,24,24,24,24,24,24,24,24,24,24,24,24,24,24,24,24,
    24,24,24,24,24,24,24,24,24]
private def tab3At23 : Array ℕ := #[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]
private def tab3At24 : Array ℕ := #[24,24,24,24,24,24,24,24,24,24,24,24,24,24,24,24,24,24,24,
    24,24,24,24,24,24,24,24,24]
private def tab3At25 : Array ℕ := #[30,30,30,30,30,30,30,30,30,30,30,30,30,30,30,30,30,30,30,
    30,30,30,30,30,30,30,30,30]
private def tab3At26 : Array ℕ := #[72,72,72,72,72,72,72,72,72,72,72,72,72,72,72,72,72,72,72,
    72,72,72,72,72,72,72,72,72]
private def tab3At27 : Array ℕ := #[32,32,32,32,32,32,32,32,32,32,32,32,32,32,32,32,32,32,32,
    32,32,32,32,32,32,32,32,32]
private def tab3At28 : Array ℕ := #[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]
private def tab3At29 : Array ℕ := #[72,72,72,72,72,72,72,72,72,72,72,72,72,72,72,72,72,72,72,
    72,72,72,72,72,72,72,72,72]
private def tab3At30 : Array ℕ := #[48,48,48,48,48,48,48,48,48,48,48,48,48,48,48,48,48,48,48,
    48,48,48,48,48,48,48,48,48]
private def tab3At31 : Array ℕ := #[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]
private def tab3At32 : Array ℕ := #[12,12,12,12,12,12,12,12,12,12,12,12,12,12,12,12,12,12,12,
    12,12,12,12,12,12,12,12,12]
private def tab3At33 : Array ℕ := #[48,48,48,48,48,48,48,48,48,48,48,48,48,48,48,48,48,48,48,
    48,48,48,48,48,48,48,48,48]
private def tab3At34 : Array ℕ := #[48,48,48,48,48,48,48,48,48,48,48,48,48,48,48,48,48,48,48,
    48,48,48,48,48,48,48,48,48]
private def tab3At35 : Array ℕ := #[48,48,48,48,48,48,48,48,48,48,48,48,48,48,48,48,48,48,48,
    48,48,48,48,48,48,48,48,48]
private def tab3At36 : Array ℕ := #[30,30,30,30,30,30,30,30,30,30,30,30,30,30,30,30,30,30,30,
    30,30,30,30,30,30,30,30,30]
private def tab3At37 : Array ℕ := #[24,24,24,24,24,24,24,24,24,24,24,24,24,24,24,24,24,24,24,
    24,24,24,24,24,24,24,24,24]
private def tab3At38 : Array ℕ := #[72,72,72,72,72,72,72,72,72,72,72,72,72,72,72,72,72,72,72,
    72,72,72,72,72,72,72,72,72]
private def tab3At39 : Array ℕ := #[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]
private def tab3At40 : Array ℕ := #[24,24,24,24,24,24,24,24,24,24,24,24,24,24,24,24,24,24,24,
    24,24,24,24,24,24,24,24,24]
private def tab3At41 : Array ℕ := #[96,96,96,96,96,96,96,96,96,96,96,96,96,96,96,96,96,96,96,
    96,96,96,96,96,96,96,96,96]
private def tab3At42 : Array ℕ := #[48,48,48,48,48,48,48,48,48,48,48,48,48,48,48,48,48,48,48,
    48,48,48,48,48,48,48,48,48]
private def tab3At43 : Array ℕ := #[24,24,24,24,24,24,24,24,24,24,24,24,24,24,24,24,24,24,24,
    24,24,24,24,24,24,24,24,24]
private def tab3At44 : Array ℕ := #[24,24,24,24,24,24,24,24,24,24,24,24,24,24,24,24,24,24,24,
    24,24,24,24,24,24,24,24,24]
private def tab3At45 : Array ℕ := #[72,72,72,72,72,72,72,72,72,72,72,72,72,72,72,72,72,72,72,
    72,72,72,72,72,72,72,72,72]
private def tab3At46 : Array ℕ := #[48,48,48,48,48,48,48,48,48,48,48,48,48,48,48,48,48,48,48,
    48,48,48,48,48,48,48,48,48]
private def tab3At47 : Array ℕ := #[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]
private def tab3At48 : Array ℕ := #[8,8,8,8,8,8,8,8,8,8,8,8,8,8,8,8,8,8,8,8,8,8,8,8,8,8,8,8]
private def tab3At49 : Array ℕ := #[54,54,54,54,54,54,54,54,54,54,54,54,54,54,54,54,54,54,54,
    54,54,54,54,54,54,54,54,54]
private def tab3At50 : Array ℕ := #[84,84,84,84,84,84,84,84,84,84,84,84,84,84,84,84,84,84,84,
    84,84,84,84,84,84,84,84,84]
private def tab3At51 : Array ℕ := #[48,48,48,48,48,48,48,48,48,48,48,48,48,48,48,48,48,48,48,
    48,48,48,48,48,48,48,48,48]
private def tab3At52 : Array ℕ := #[24,24,24,24,24,24,24,24,24,24,24,24,24,24,24,24,24,24,24,
    24,24,24,24,24,24,24,24,24]
private def tab3At53 : Array ℕ := #[72,72,72,72,72,72,72,72,72,72,72,72,72,72,72,72,72,72,72,
    72,72,72,72,72,72,72,72,72]
private def tab3At54 : Array ℕ := #[96,96,96,96,96,96,96,96,96,96,96,96,96,96,96,96,96,96,96,
    96,96,96,96,96,96,96,96,96]
private def tab3At55 : Array ℕ := #[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]
private def tab3At56 : Array ℕ := #[48,48,48,48,48,48,48,48,48,48,48,48,48,48,48,48,48,48,48,
    48,48,48,48,48,48,48,48,48]
private def tab3At57 : Array ℕ := #[48,48,48,48,48,48,48,48,48,48,48,48,48,48,48,48,48,48,48,
    48,48,48,48,48,48,48,48,48]
private def tab3At58 : Array ℕ := #[24,24,24,24,24,24,24,24,24,24,24,24,24,24,24,24,24,24,24,
    24,24,24,24,24,24,24,24,24]
private def tab3At59 : Array ℕ := #[72,72,72,72,72,72,72,72,72,72,72,72,72,72,72,72,72,72,72,
    72,72,72,72,72,72,72,72,72]
private def tab3At60 : Array ℕ := #[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]
private def tab3At61 : Array ℕ := #[72,72,72,72,72,72,72,72,72,72,72,72,72,72,72,72,72,72,72,
    72,72,72,72,72,72,72,72,72]
private def tab3At62 : Array ℕ := #[96,96,96,96,96,96,96,96,96,96,96,96,96,96,96,96,96,96,96,
    96,96,96,96,96,96,96,96,96]
private def tab3At63 : Array ℕ := #[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]
private def tab3At64 : Array ℕ := #[6,6,6,6,6,6,6,6,6,6,6,6,6,6,6,6,6,6,6,6,6,6,6,6,6,6,6,6]
private def tab3 : Matrix (Fin 65) (Fin 28) ℕ := fun i j =>
  ((#[tab3At0,tab3At1,tab3At2,tab3At3,tab3At4,tab3At5,tab3At6,tab3At7,tab3At8,tab3At9,
    tab3At10,tab3At11,tab3At12,tab3At13,tab3At14,tab3At15,tab3At16,tab3At17,tab3At18,
    tab3At19,tab3At20,tab3At21,tab3At22,tab3At23,tab3At24,tab3At25,tab3At26,tab3At27,
    tab3At28,tab3At29,tab3At30,tab3At31,tab3At32,tab3At33,tab3At34,tab3At35,tab3At36,
    tab3At37,tab3At38,tab3At39,tab3At40,tab3At41,tab3At42,tab3At43,tab3At44,tab3At45,
    tab3At46,tab3At47,tab3At48,tab3At49,tab3At50,tab3At51,tab3At52,tab3At53,tab3At54,
    tab3At55,tab3At56,tab3At57,tab3At58,tab3At59,tab3At60,tab3At61,tab3At62,tab3At63,
    tab3At64] : Array (Array ℕ))[i.val]!).getD j.val 0
private def dataN (k : Fin 4) := (![tab0,tab1,tab2,tab3]:Fin 4 → Matrix (Fin 65) (Fin 28) ℕ) k
private def V (k : Fin 4) : Matrix (Fin 65) (Fin 28) ℚ := fun n t => (dataN k n t:ℚ)
private lemma digitAt0 : ∀ (k:Fin 4) (n:Fin 65),packed 0/base^(4^k.val*n.val)%base=dataN k n 0 := by
  decide +kernel
private lemma digitAt1 : ∀ (k:Fin 4) (n:Fin 65),packed 1/base^(4^k.val*n.val)%base=dataN k n 1 := by
  decide +kernel
private lemma digitAt2 : ∀ (k:Fin 4) (n:Fin 65),packed 2/base^(4^k.val*n.val)%base=dataN k n 2 := by
  decide +kernel
private lemma digitAt3 : ∀ (k:Fin 4) (n:Fin 65),packed 3/base^(4^k.val*n.val)%base=dataN k n 3 := by
  decide +kernel
private lemma digitAt4 : ∀ (k:Fin 4) (n:Fin 65),packed 4/base^(4^k.val*n.val)%base=dataN k n 4 := by
  decide +kernel
private lemma digitAt5 : ∀ (k:Fin 4) (n:Fin 65),packed 5/base^(4^k.val*n.val)%base=dataN k n 5 := by
  decide +kernel
private lemma digitAt6 : ∀ (k:Fin 4) (n:Fin 65),packed 6/base^(4^k.val*n.val)%base=dataN k n 6 := by
  decide +kernel
private lemma digitAt7 : ∀ (k:Fin 4) (n:Fin 65),packed 7/base^(4^k.val*n.val)%base=dataN k n 7 := by
  decide +kernel
private lemma digitAt8 : ∀ (k:Fin 4) (n:Fin 65),packed 8/base^(4^k.val*n.val)%base=dataN k n 8 := by
  decide +kernel
private lemma digitAt9 : ∀ (k:Fin 4) (n:Fin 65),packed 9/base^(4^k.val*n.val)%base=dataN k n 9 := by
  decide +kernel
private lemma digitAt10 : ∀ (k:Fin 4) (n:Fin 65),packed 10/base^(4^k.val*n.val)%base=dataN k
    n 10 := by
  decide +kernel
private lemma digitAt11 : ∀ (k:Fin 4) (n:Fin 65),packed 11/base^(4^k.val*n.val)%base=dataN k
    n 11 := by
  decide +kernel
private lemma digitAt12 : ∀ (k:Fin 4) (n:Fin 65),packed 12/base^(4^k.val*n.val)%base=dataN k
    n 12 := by
  decide +kernel
private lemma digitAt13 : ∀ (k:Fin 4) (n:Fin 65),packed 13/base^(4^k.val*n.val)%base=dataN k
    n 13 := by
  decide +kernel
private lemma digitAt14 : ∀ (k:Fin 4) (n:Fin 65),packed 14/base^(4^k.val*n.val)%base=dataN k
    n 14 := by
  decide +kernel
private lemma digitAt15 : ∀ (k:Fin 4) (n:Fin 65),packed 15/base^(4^k.val*n.val)%base=dataN k
    n 15 := by
  decide +kernel
private lemma digitAt16 : ∀ (k:Fin 4) (n:Fin 65),packed 16/base^(4^k.val*n.val)%base=dataN k
    n 16 := by
  decide +kernel
private lemma digitAt17 : ∀ (k:Fin 4) (n:Fin 65),packed 17/base^(4^k.val*n.val)%base=dataN k
    n 17 := by
  decide +kernel
private lemma digitAt18 : ∀ (k:Fin 4) (n:Fin 65),packed 18/base^(4^k.val*n.val)%base=dataN k
    n 18 := by
  decide +kernel
private lemma digitAt19 : ∀ (k:Fin 4) (n:Fin 65),packed 19/base^(4^k.val*n.val)%base=dataN k
    n 19 := by
  decide +kernel
private lemma digitAt20 : ∀ (k:Fin 4) (n:Fin 65),packed 20/base^(4^k.val*n.val)%base=dataN k
    n 20 := by
  decide +kernel
private lemma digitAt21 : ∀ (k:Fin 4) (n:Fin 65),packed 21/base^(4^k.val*n.val)%base=dataN k
    n 21 := by
  decide +kernel
private lemma digitAt22 : ∀ (k:Fin 4) (n:Fin 65),packed 22/base^(4^k.val*n.val)%base=dataN k
    n 22 := by
  decide +kernel
private lemma digitAt23 : ∀ (k:Fin 4) (n:Fin 65),packed 23/base^(4^k.val*n.val)%base=dataN k
    n 23 := by
  decide +kernel
private lemma digitAt24 : ∀ (k:Fin 4) (n:Fin 65),packed 24/base^(4^k.val*n.val)%base=dataN k
    n 24 := by
  decide +kernel
private lemma digitAt25 : ∀ (k:Fin 4) (n:Fin 65),packed 25/base^(4^k.val*n.val)%base=dataN k
    n 25 := by
  decide +kernel
private lemma digitAt26 : ∀ (k:Fin 4) (n:Fin 65),packed 26/base^(4^k.val*n.val)%base=dataN k
    n 26 := by
  decide +kernel
private lemma digitAt27 : ∀ (k:Fin 4) (n:Fin 65),packed 27/base^(4^k.val*n.val)%base=dataN k
    n 27 := by
  decide +kernel
private lemma trueV (k : Fin 4) : sectionM k=V k := by
  ext n t; unfold sectionM V; rw [digit _ (small t),val3]; congr 1; fin_cases t
  · exact digitAt0 k n
  · exact digitAt1 k n
  · exact digitAt2 k n
  · exact digitAt3 k n
  · exact digitAt4 k n
  · exact digitAt5 k n
  · exact digitAt6 k n
  · exact digitAt7 k n
  · exact digitAt8 k n
  · exact digitAt9 k n
  · exact digitAt10 k n
  · exact digitAt11 k n
  · exact digitAt12 k n
  · exact digitAt13 k n
  · exact digitAt14 k n
  · exact digitAt15 k n
  · exact digitAt16 k n
  · exact digitAt17 k n
  · exact digitAt18 k n
  · exact digitAt19 k n
  · exact digitAt20 k n
  · exact digitAt21 k n
  · exact digitAt22 k n
  · exact digitAt23 k n
  · exact digitAt24 k n
  · exact digitAt25 k n
  · exact digitAt26 k n
  · exact digitAt27 k n
private def C0At0 : Array ℚ := #[1,0,0,0,0,0,-1/2,0,-1/4,0,1/8,3/16,0,0,0,0,0,0,-1/2,0,-1/4,0,
    1/8,3/16,0,0,1/8,1/16]
private def C0At1 : Array ℚ := #[0,1,0,0,0,0,1,0,1/2,0,-1/4,-3/8,0,0,0,0,0,0,1/2,0,1/4,0,-1/8,
    -3/16,0,0,-1/8,-1/16]
private def C0At2 : Array ℚ := #[0,0,1,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,-1/2,0,0,-1/2,-1/4,
    -1/4,0,-3/8,-1/16]
private def C0At3 : Array ℚ := #[0,0,0,1,0,0,1/2,0,-1/4,0,-3/8,-1/16,0,0,0,0,0,0,1/2,0,1/4,0,
    -1/8,-3/16,0,0,-1/8,-1/16]
private def C0At4 : Array ℚ := #[0,0,0,0,1,0,0,0,1,0,1/2,-1/4,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]
private def C0At5 : Array ℚ := #[0,0,0,0,0,1,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]
private def C0At6 : Array ℚ := #[0,0,0,0,0,0,0,1,0,0,1,1/2,0,0,0,0,0,0,0,1,0,0,1,1/2,1/2,0,3/4,1/8]
private def C0At7 : Array ℚ := #[0,0,0,0,0,0,0,0,0,1,0,1,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]
private def C0At8 : Array ℚ := #[0,0,0,0,0,0,0,0,0,0,0,0,1,0,0,0,0,0,1/2,0,-1/4,0,-3/8,-1/16,
    0,0,-3/8,-3/16]
private def C0At9 : Array ℚ := #[0,0,0,0,0,0,0,0,0,0,0,0,0,1,0,0,0,0,0,1/2,0,0,1/2,1/4,-1/4,0,
    1/8,3/16]
private def C0At10 : Array ℚ := #[0,0,0,0,0,0,0,0,0,0,0,0,0,0,1,0,0,0,0,0,1,0,1/2,-1/4,0,0,1/2,1/4]
private def C0At11 : Array ℚ := #[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,1,0,0,0,0,0,0,0,0,0,0,0,0]
private def C0At12 : Array ℚ := #[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,1,0,0,0,0,0,0,0,1,0,1/2,-1/4]
private def C0At13 : Array ℚ := #[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,1,0,0,0,0,0,0,0,0,0,0]
private def C0At14 : Array ℚ := #[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,1,0,1,0,0,0,0]
private def C0At15 : Array ℚ := #[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,1,0,1]
/-- **Initial coordinates.** A $16\times28$ rational table; the main theorem shows
`sectionM k = E * (U ^ k * C0)`. -/
public def C0 : Matrix (Fin 16) (Fin 28) ℚ := fun i j =>
  ((#[C0At0,C0At1,C0At2,C0At3,C0At4,C0At5,C0At6,C0At7,C0At8,C0At9,C0At10,C0At11,C0At12,
    C0At13,C0At14,C0At15] : Array (Array ℚ))[i.val]!).getD j.val 0
private def UAt0 : Array ℚ := #[1,1,0,1,0,0,0,0,1,0,0,0,0,0,0,0]
private def UAt1 : Array ℚ := #[0,0,1,0,0,0,1,0,0,1,0,0,0,0,0,0]
private def UAt2 : Array ℚ := #[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]
private def UAt3 : Array ℚ := #[0,0,0,0,1,0,0,0,0,0,1,0,0,0,0,0]
private def UAt4 : Array ℚ := #[0,0,0,0,0,1,0,1,0,0,0,1,0,0,1,0]
private def UAt5 : Array ℚ := #[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]
private def UAt6 : Array ℚ := #[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]
private def UAt7 : Array ℚ := #[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]
private def UAt8 : Array ℚ := #[0,0,0,0,0,0,0,0,0,0,0,0,1,0,0,0]
private def UAt9 : Array ℚ := #[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]
private def UAt10 : Array ℚ := #[0,0,0,0,0,0,0,0,0,0,0,0,0,1,0,1]
private def UAt11 : Array ℚ := #[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]
private def UAt12 : Array ℚ := #[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]
private def UAt13 : Array ℚ := #[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]
private def UAt14 : Array ℚ := #[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]
private def UAt15 : Array ℚ := #[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]
/-- **The endomorphism.** A $16\times16$ rational table; the main theorem shows that it realizes the
four extractions and satisfies $U^4=U^3$. -/
public def U : Matrix (Fin 16) (Fin 16) ℚ := fun i j =>
  ((#[UAt0,UAt1,UAt2,UAt3,UAt4,UAt5,UAt6,UAt7,UAt8,UAt9,UAt10,UAt11,UAt12,UAt13,UAt14,
    UAt15] : Array (Array ℚ))[i.val]!).getD j.val 0
private def check {m n : ℕ} (a b : Matrix (Fin m) (Fin n) ℚ) :=
  (List.finRange m).all fun i => (List.finRange n).all fun j => decide (a i j=b i j)
private lemma matEq {m n : ℕ} (a b : Matrix (Fin m) (Fin n) ℚ) (h : check a b = true) : a=b := by
  ext i j; simp only [check,List.all_eq_true,decide_eq_true_eq] at h
  exact h i (List.mem_finRange _) j (List.mem_finRange _)
private def powU0At0 : Array ℚ := #[1,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]
private def powU0At1 : Array ℚ := #[0,1,0,0,0,0,0,0,0,0,0,0,0,0,0,0]
private def powU0At2 : Array ℚ := #[0,0,1,0,0,0,0,0,0,0,0,0,0,0,0,0]
private def powU0At3 : Array ℚ := #[0,0,0,1,0,0,0,0,0,0,0,0,0,0,0,0]
private def powU0At4 : Array ℚ := #[0,0,0,0,1,0,0,0,0,0,0,0,0,0,0,0]
private def powU0At5 : Array ℚ := #[0,0,0,0,0,1,0,0,0,0,0,0,0,0,0,0]
private def powU0At6 : Array ℚ := #[0,0,0,0,0,0,1,0,0,0,0,0,0,0,0,0]
private def powU0At7 : Array ℚ := #[0,0,0,0,0,0,0,1,0,0,0,0,0,0,0,0]
private def powU0At8 : Array ℚ := #[0,0,0,0,0,0,0,0,1,0,0,0,0,0,0,0]
private def powU0At9 : Array ℚ := #[0,0,0,0,0,0,0,0,0,1,0,0,0,0,0,0]
private def powU0At10 : Array ℚ := #[0,0,0,0,0,0,0,0,0,0,1,0,0,0,0,0]
private def powU0At11 : Array ℚ := #[0,0,0,0,0,0,0,0,0,0,0,1,0,0,0,0]
private def powU0At12 : Array ℚ := #[0,0,0,0,0,0,0,0,0,0,0,0,1,0,0,0]
private def powU0At13 : Array ℚ := #[0,0,0,0,0,0,0,0,0,0,0,0,0,1,0,0]
private def powU0At14 : Array ℚ := #[0,0,0,0,0,0,0,0,0,0,0,0,0,0,1,0]
private def powU0At15 : Array ℚ := #[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,1]
private def powU0 : Matrix (Fin 16) (Fin 16) ℚ := fun i j =>
  ((#[powU0At0,powU0At1,powU0At2,powU0At3,powU0At4,powU0At5,powU0At6,powU0At7,powU0At8,
    powU0At9,powU0At10,powU0At11,powU0At12,powU0At13,powU0At14,powU0At15] : Array
      (Array ℚ))[i.val]!).getD j.val 0
private def powU1At0 : Array ℚ := #[1,1,0,1,0,0,0,0,1,0,0,0,0,0,0,0]
private def powU1At1 : Array ℚ := #[0,0,1,0,0,0,1,0,0,1,0,0,0,0,0,0]
private def powU1At2 : Array ℚ := #[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]
private def powU1At3 : Array ℚ := #[0,0,0,0,1,0,0,0,0,0,1,0,0,0,0,0]
private def powU1At4 : Array ℚ := #[0,0,0,0,0,1,0,1,0,0,0,1,0,0,1,0]
private def powU1At5 : Array ℚ := #[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]
private def powU1At6 : Array ℚ := #[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]
private def powU1At7 : Array ℚ := #[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]
private def powU1At8 : Array ℚ := #[0,0,0,0,0,0,0,0,0,0,0,0,1,0,0,0]
private def powU1At9 : Array ℚ := #[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]
private def powU1At10 : Array ℚ := #[0,0,0,0,0,0,0,0,0,0,0,0,0,1,0,1]
private def powU1At11 : Array ℚ := #[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]
private def powU1At12 : Array ℚ := #[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]
private def powU1At13 : Array ℚ := #[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]
private def powU1At14 : Array ℚ := #[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]
private def powU1At15 : Array ℚ := #[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]
private def powU1 : Matrix (Fin 16) (Fin 16) ℚ := fun i j =>
  ((#[powU1At0,powU1At1,powU1At2,powU1At3,powU1At4,powU1At5,powU1At6,powU1At7,powU1At8,
    powU1At9,powU1At10,powU1At11,powU1At12,powU1At13,powU1At14,powU1At15] : Array
      (Array ℚ))[i.val]!).getD j.val 0
private def powU2At0 : Array ℚ := #[1,1,1,1,1,0,1,0,1,1,1,0,1,0,0,0]
private def powU2At1 : Array ℚ := #[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]
private def powU2At2 : Array ℚ := #[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]
private def powU2At3 : Array ℚ := #[0,0,0,0,0,1,0,1,0,0,0,1,0,1,1,1]
private def powU2At4 : Array ℚ := #[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]
private def powU2At5 : Array ℚ := #[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]
private def powU2At6 : Array ℚ := #[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]
private def powU2At7 : Array ℚ := #[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]
private def powU2At8 : Array ℚ := #[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]
private def powU2At9 : Array ℚ := #[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]
private def powU2At10 : Array ℚ := #[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]
private def powU2At11 : Array ℚ := #[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]
private def powU2At12 : Array ℚ := #[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]
private def powU2At13 : Array ℚ := #[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]
private def powU2At14 : Array ℚ := #[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]
private def powU2At15 : Array ℚ := #[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]
private def powU2 : Matrix (Fin 16) (Fin 16) ℚ := fun i j =>
  ((#[powU2At0,powU2At1,powU2At2,powU2At3,powU2At4,powU2At5,powU2At6,powU2At7,powU2At8,
    powU2At9,powU2At10,powU2At11,powU2At12,powU2At13,powU2At14,powU2At15] : Array
      (Array ℚ))[i.val]!).getD j.val 0
private def powU3At0 : Array ℚ := #[1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1]
private def powU3At1 : Array ℚ := #[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]
private def powU3At2 : Array ℚ := #[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]
private def powU3At3 : Array ℚ := #[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]
private def powU3At4 : Array ℚ := #[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]
private def powU3At5 : Array ℚ := #[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]
private def powU3At6 : Array ℚ := #[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]
private def powU3At7 : Array ℚ := #[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]
private def powU3At8 : Array ℚ := #[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]
private def powU3At9 : Array ℚ := #[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]
private def powU3At10 : Array ℚ := #[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]
private def powU3At11 : Array ℚ := #[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]
private def powU3At12 : Array ℚ := #[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]
private def powU3At13 : Array ℚ := #[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]
private def powU3At14 : Array ℚ := #[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]
private def powU3At15 : Array ℚ := #[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]
private def powU3 : Matrix (Fin 16) (Fin 16) ℚ := fun i j =>
  ((#[powU3At0,powU3At1,powU3At2,powU3At3,powU3At4,powU3At5,powU3At6,powU3At7,powU3At8,
    powU3At9,powU3At10,powU3At11,powU3At12,powU3At13,powU3At14,powU3At15] : Array
      (Array ℚ))[i.val]!).getD j.val 0
private def powU4At0 : Array ℚ := #[1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1]
private def powU4At1 : Array ℚ := #[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]
private def powU4At2 : Array ℚ := #[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]
private def powU4At3 : Array ℚ := #[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]
private def powU4At4 : Array ℚ := #[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]
private def powU4At5 : Array ℚ := #[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]
private def powU4At6 : Array ℚ := #[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]
private def powU4At7 : Array ℚ := #[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]
private def powU4At8 : Array ℚ := #[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]
private def powU4At9 : Array ℚ := #[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]
private def powU4At10 : Array ℚ := #[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]
private def powU4At11 : Array ℚ := #[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]
private def powU4At12 : Array ℚ := #[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]
private def powU4At13 : Array ℚ := #[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]
private def powU4At14 : Array ℚ := #[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]
private def powU4At15 : Array ℚ := #[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]
private def powU4 : Matrix (Fin 16) (Fin 16) ℚ := fun i j =>
  ((#[powU4At0,powU4At1,powU4At2,powU4At3,powU4At4,powU4At5,powU4At6,powU4At7,powU4At8,
    powU4At9,powU4At10,powU4At11,powU4At12,powU4At13,powU4At14,powU4At15] : Array
      (Array ℚ))[i.val]!).getD j.val 0
private def T (k : Fin 5) := (![powU0,powU1,powU2,powU3,powU4]:Fin 5 → Matrix (Fin 16) (Fin 16) ℚ) k
private lemma up (k : Fin 5) : U^k.val=T k := by
  have zero : (1:Matrix (Fin 16) (Fin 16) ℚ)=T 0 := matEq _ _ (by decide +kernel)
  have inc (j:Fin 4) : T j.castSucc*U=T j.succ := matEq _ _ ((by decide +kernel : ∀ j:Fin 4,
    check (T j.castSucc*U) (T j.succ)=true) j)
  refine Fin.induction ?_ (fun j ih => ?_) k
  · exact zero
  · rw [Fin.val_succ,pow_succ,show U^j.val=T j.castSucc from ih,inc]
/-- **Initial basis.** The columns of `sectionM 0` for 16 chosen products. -/
public def E : Matrix (Fin 65) (Fin 16) ℚ := fun n i => sectionM 0 n ((![0,1,2,3,4,5,7,9,12,
    13,14,15,16,17,21,25]:Fin 16 → Fin 28) i)
private def E' : Matrix (Fin 65) (Fin 16) ℚ := fun n i => V 0 n ((![0,1,2,3,4,5,7,9,12,13,14,
    15,16,17,21,25]:Fin 16 → Fin 28) i)
private lemma ee : E=E' := by unfold E E'; rw [trueV]
private def rowIdx : Fin 16 → Fin 65 := ![0,1,2,3,4,5,6,8,9,10,11,12,14,16,17,20]
private def leftIAt0 : Array ℚ := #[1/32,0,0,0,1/16,0,0,-1/32,0,0,0,-1/32,1/32,1/64,0,-1/64]
private def leftIAt1 : Array ℚ := #[-1/32,-17/128,0,1/32,-1/16,1/32,0,1/32,5/128,0,-1/32,1/32,
    -1/32,-1/64,1/128,1/64]
private def leftIAt2 : Array ℚ := #[3/32,7/32,0,0,-3/32,0,0,1/32,-3/32,1/16,0,3/64,-1/32,
    -5/64,1/32,1/128]
private def leftIAt3 : Array ℚ := #[-1/32,3/64,0,-1/16,-1/16,1/16,0,1/32,1/64,0,1/16,1/32,
    -1/32,-1/64,-3/64,1/64]
private def leftIAt4 : Array ℚ := #[0,-3/32,0,0,0,-1/8,0,0,-1/32,0,0,0,0,0,3/32,0]
private def leftIAt5 : Array ℚ := #[0,0,0,3/8,0,0,0,0,0,0,-1/8,0,0,0,0,0]
private def leftIAt6 : Array ℚ := #[-3/16,0,0,0,3/16,0,0,-1/16,0,-1/8,0,-3/32,1/16,5/32,0,-1/64]
private def leftIAt7 : Array ℚ := #[0,3/8,0,-3/8,0,0,0,0,1/8,0,1/8,0,0,0,-1/8,0]
private def leftIAt8 : Array ℚ := #[-3/32,11/128,0,1/32,1/16,-3/32,0,3/32,-7/128,0,-1/32,
    -1/32,1/32,-3/64,5/128,-1/64]
private def leftIAt9 : Array ℚ := #[7/32,-7/32,0,0,1/32,0,0,-3/32,3/32,1/16,0,-1/64,-1/32,
    -1/64,-1/32,5/128]
private def leftIAt10 : Array ℚ := #[1/8,3/32,0,0,-1/4,1/8,0,-1/8,1/32,0,0,1/8,0,1/16,-3/32,1/16]
private def leftIAt11 : Array ℚ := #[0,0,0,-3/8,0,0,1/4,0,0,0,1/8,0,-1/8,0,0,0]
private def leftIAt12 : Array ℚ := #[-5/8,0,0,0,1/8,0,0,1/8,0,0,0,-1/16,0,3/16,0,-3/32]
private def leftIAt13 : Array ℚ := #[0,0,1/2,0,0,0,-1/4,0,0,-1/4,0,0,1/8,0,0,0]
private def leftIAt14 : Array ℚ := #[0,-3/8,0,3/8,1/2,0,-1/4,0,-1/8,0,-1/8,0,1/8,0,1/8,-1/8]
private def leftIAt15 : Array ℚ := #[3/2,0,-1/2,0,-1/2,0,1/4,0,0,1/4,0,0,-1/8,-1/4,0,1/8]
private def leftI : Matrix (Fin 16) (Fin 16) ℚ := fun i j =>
  ((#[leftIAt0,leftIAt1,leftIAt2,leftIAt3,leftIAt4,leftIAt5,leftIAt6,leftIAt7,leftIAt8,
    leftIAt9,leftIAt10,leftIAt11,leftIAt12,leftIAt13,leftIAt14,leftIAt15] : Array
      (Array ℚ))[i.val]!).getD j.val 0
private lemma faithful : Function.Injective E.mulVec := by
  let A:=E.submatrix rowIdx id
  have ident : leftI*A=1 := by unfold A; rw [ee]; exact matEq _ _ (by decide +kernel)
  intro x y h; have eq:A.mulVec x=A.mulVec y := funext fun i => congrFun h (rowIdx i)
  have r:=congrArg leftI.mulVec eq
  simpa only [Matrix.mulVec_mulVec,ident,Matrix.one_mulVec] using r
private def uC0At0 : Array ℚ := #[1,0,0,0,0,0,-1/2,0,-1/4,0,1/8,3/16,0,0,0,0,0,0,-1/2,0,-1/4,
    0,1/8,3/16,0,0,1/8,1/16]
private def uC0At1 : Array ℚ := #[0,1,0,0,0,0,1,0,1/2,0,-1/4,-3/8,0,0,0,0,0,0,1/2,0,1/4,0,
    -1/8,-3/16,0,0,-1/8,-1/16]
private def uC0At2 : Array ℚ := #[0,0,1,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,-1/2,0,0,-1/2,-1/4,
    -1/4,0,-3/8,-1/16]
private def uC0At3 : Array ℚ := #[0,0,0,1,0,0,1/2,0,-1/4,0,-3/8,-1/16,0,0,0,0,0,0,1/2,0,1/4,0,
    -1/8,-3/16,0,0,-1/8,-1/16]
private def uC0At4 : Array ℚ := #[0,0,0,0,1,0,0,0,1,0,1/2,-1/4,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]
private def uC0At5 : Array ℚ := #[0,0,0,0,0,1,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]
private def uC0At6 : Array ℚ := #[0,0,0,0,0,0,0,1,0,0,1,1/2,0,0,0,0,0,0,0,1,0,0,1,1/2,1/2,0,3/4,1/8]
private def uC0At7 : Array ℚ := #[0,0,0,0,0,0,0,0,0,1,0,1,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]
private def uC0At8 : Array ℚ := #[0,0,0,0,0,0,0,0,0,0,0,0,1,0,0,0,0,0,1/2,0,-1/4,0,-3/8,-1/16,
    0,0,-3/8,-3/16]
private def uC0At9 : Array ℚ := #[0,0,0,0,0,0,0,0,0,0,0,0,0,1,0,0,0,0,0,1/2,0,0,1/2,1/4,-1/4,
    0,1/8,3/16]
private def uC0At10 : Array ℚ := #[0,0,0,0,0,0,0,0,0,0,0,0,0,0,1,0,0,0,0,0,1,0,1/2,-1/4,0,0,1/2,1/4]
private def uC0At11 : Array ℚ := #[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,1,0,0,0,0,0,0,0,0,0,0,0,0]
private def uC0At12 : Array ℚ := #[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,1,0,0,0,0,0,0,0,1,0,1/2,-1/4]
private def uC0At13 : Array ℚ := #[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,1,0,0,0,0,0,0,0,0,0,0]
private def uC0At14 : Array ℚ := #[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,1,0,1,0,0,0,0]
private def uC0At15 : Array ℚ := #[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,1,0,1]
private def uC0 : Matrix (Fin 16) (Fin 28) ℚ := fun i j =>
  ((#[uC0At0,uC0At1,uC0At2,uC0At3,uC0At4,uC0At5,uC0At6,uC0At7,uC0At8,uC0At9,uC0At10,uC0At11,
    uC0At12,uC0At13,uC0At14,uC0At15] : Array (Array ℚ))[i.val]!).getD j.val 0
private def uC1At0 : Array ℚ := #[1,1,0,1,0,0,1,0,0,0,-1/2,-1/4,1,0,0,0,0,0,1,0,0,0,-1/2,-1/4,
    0,0,-1/2,-1/4]
private def uC1At1 : Array ℚ := #[0,0,1,0,0,0,0,1,0,0,1,1/2,0,1,0,0,0,0,0,1,0,0,1,1/2,0,0,1/2,1/4]
private def uC1At2 : Array ℚ := #[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]
private def uC1At3 : Array ℚ := #[0,0,0,0,1,0,0,0,1,0,1/2,-1/4,0,0,1,0,0,0,0,0,1,0,1/2,-1/4,0,
    0,1/2,1/4]
private def uC1At4 : Array ℚ := #[0,0,0,0,0,1,0,0,0,1,0,1,0,0,0,1,0,0,0,0,0,1,0,1,0,0,0,0]
private def uC1At5 : Array ℚ := #[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]
private def uC1At6 : Array ℚ := #[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]
private def uC1At7 : Array ℚ := #[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]
private def uC1At8 : Array ℚ := #[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,1,0,0,0,0,0,0,0,1,0,1/2,-1/4]
private def uC1At9 : Array ℚ := #[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]
private def uC1At10 : Array ℚ := #[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,1,0,0,0,0,0,0,0,1,0,1]
private def uC1At11 : Array ℚ := #[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]
private def uC1At12 : Array ℚ := #[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]
private def uC1At13 : Array ℚ := #[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]
private def uC1At14 : Array ℚ := #[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]
private def uC1At15 : Array ℚ := #[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]
private def uC1 : Matrix (Fin 16) (Fin 28) ℚ := fun i j =>
  ((#[uC1At0,uC1At1,uC1At2,uC1At3,uC1At4,uC1At5,uC1At6,uC1At7,uC1At8,uC1At9,uC1At10,uC1At11,
    uC1At12,uC1At13,uC1At14,uC1At15] : Array (Array ℚ))[i.val]!).getD j.val 0
private def uC2At0 : Array ℚ := #[1,1,1,1,1,0,1,1,1,0,1,0,1,1,1,0,1,0,1,1,1,0,1,0,1,0,1,0]
private def uC2At1 : Array ℚ := #[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]
private def uC2At2 : Array ℚ := #[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]
private def uC2At3 : Array ℚ := #[0,0,0,0,0,1,0,0,0,1,0,1,0,0,0,1,0,1,0,0,0,1,0,1,0,1,0,1]
private def uC2At4 : Array ℚ := #[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]
private def uC2At5 : Array ℚ := #[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]
private def uC2At6 : Array ℚ := #[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]
private def uC2At7 : Array ℚ := #[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]
private def uC2At8 : Array ℚ := #[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]
private def uC2At9 : Array ℚ := #[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]
private def uC2At10 : Array ℚ := #[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]
private def uC2At11 : Array ℚ := #[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]
private def uC2At12 : Array ℚ := #[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]
private def uC2At13 : Array ℚ := #[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]
private def uC2At14 : Array ℚ := #[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]
private def uC2At15 : Array ℚ := #[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]
private def uC2 : Matrix (Fin 16) (Fin 28) ℚ := fun i j =>
  ((#[uC2At0,uC2At1,uC2At2,uC2At3,uC2At4,uC2At5,uC2At6,uC2At7,uC2At8,uC2At9,uC2At10,uC2At11,
    uC2At12,uC2At13,uC2At14,uC2At15] : Array (Array ℚ))[i.val]!).getD j.val 0
private def uC3At0 : Array ℚ := #[1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1]
private def uC3At1 : Array ℚ := #[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]
private def uC3At2 : Array ℚ := #[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]
private def uC3At3 : Array ℚ := #[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]
private def uC3At4 : Array ℚ := #[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]
private def uC3At5 : Array ℚ := #[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]
private def uC3At6 : Array ℚ := #[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]
private def uC3At7 : Array ℚ := #[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]
private def uC3At8 : Array ℚ := #[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]
private def uC3At9 : Array ℚ := #[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]
private def uC3At10 : Array ℚ := #[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]
private def uC3At11 : Array ℚ := #[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]
private def uC3At12 : Array ℚ := #[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]
private def uC3At13 : Array ℚ := #[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]
private def uC3At14 : Array ℚ := #[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]
private def uC3At15 : Array ℚ := #[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]
private def uC3 : Matrix (Fin 16) (Fin 28) ℚ := fun i j =>
  ((#[uC3At0,uC3At1,uC3At2,uC3At3,uC3At4,uC3At5,uC3At6,uC3At7,uC3At8,uC3At9,uC3At10,uC3At11,
    uC3At12,uC3At13,uC3At14,uC3At15] : Array (Array ℚ))[i.val]!).getD j.val 0
private def uC (k : Fin 4) := (![uC0,uC1,uC2,uC3]:Fin 4 → Matrix (Fin 16) (Fin 28) ℚ) k
private lemma coord0 : T 0*C0=uC 0 := matEq _ _ (by decide +kernel)
private lemma extract0 : V 0=E'*uC 0 := matEq _ _ (by decide +kernel)
private lemma coord1 : T 1*C0=uC 1 := matEq _ _ (by decide +kernel)
private lemma extract1 : V 1=E'*uC 1 := matEq _ _ (by decide +kernel)
private lemma coord2 : T 2*C0=uC 2 := matEq _ _ (by decide +kernel)
private lemma extract2 : V 2=E'*uC 2 := matEq _ _ (by decide +kernel)
private lemma coord3 : T 3*C0=uC 3 := matEq _ _ (by decide +kernel)
private lemma extract3 : V 3=E'*uC 3 := matEq _ _ (by decide +kernel)
private lemma desc (k : Fin 4) : sectionM k=E*(U^k.val*C0) := by
  rw [trueV,ee,show U^k.val=T k.castSucc from up k.castSucc]
  fin_cases k
  · exact extract0 |>.trans (congrArg (E' * ·) coord0.symm)
  · exact extract1 |>.trans (congrArg (E' * ·) coord1.symm)
  · exact extract2 |>.trans (congrArg (E' * ·) coord2.symm)
  · exact extract3 |>.trans (congrArg (E' * ·) coord3.symm)
/-- **Truncated coefficient matrices.** `sectionM k` with the rows of index above `d` set to
zero. -/
public def truncatedM (k : Fin 4) (d : ℕ) : Matrix (Fin 65) (Fin 28) ℚ := fun n t =>
  if n.val≤d then sectionM k n t else 0
private def truncV (k : Fin 4) (d : ℕ) : Matrix (Fin 65) (Fin 28) ℚ := fun n t =>
  if n.val≤d then V k n t else 0
private lemma eqTr (k : Fin 4) (d : ℕ) : truncatedM k d=truncV k d := by
  unfold truncatedM truncV; rw [trueV]
private lemma rankCert {m n r : ℕ} (A : Matrix (Fin m) (Fin n) ℚ) (L : Matrix (Fin m) (Fin r) ℚ)
    (B : Matrix (Fin r) (Fin n) ℚ) (f : Fin r → Fin m) (g : Fin r → Fin n)
    (C : Matrix (Fin r) (Fin r) ℚ)
    (h : A = L * B) (e : C * (A.submatrix f g) = 1) : A.rank = r := by
  apply le_antisymm
  · rw [h]; exact (Matrix.rank_mul_le_left ..).trans (by simpa using L.rank_le_card_width)
  · calc r = (1:Matrix (Fin r) (Fin r) ℚ).rank := by simp [Matrix.rank_one]
         _ ≤ (A.submatrix f g).rank := e ▸ Matrix.rank_mul_le_right _ _
         _ ≤ A.rank := Matrix.rank_submatrix_le ..
private def Bk0d19At0 : Array ℚ := #[1,0,0,0,0,0,-1/2,0,-1/4,0,1/8,3/16,0,0,0,0,0,0,-1/2,0,
    -1/4,0,1/8,3/16,0,1/8,1/8,3/16]
private def Bk0d19At1 : Array ℚ := #[0,1,0,0,0,0,1,0,1/2,0,-1/4,-3/8,0,0,0,0,0,0,1/2,0,1/4,0,
    -1/8,-3/16,0,-1/8,-1/8,-3/16]
private def Bk0d19At2 : Array ℚ := #[0,0,1,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,-1/2,0,0,-1/2,-1/4,
    -1/4,-1/16,-3/8,-1/8]
private def Bk0d19At3 : Array ℚ := #[0,0,0,1,0,0,1/2,0,-1/4,0,-3/8,-1/16,0,0,0,0,0,0,1/2,0,
    1/4,0,-1/8,-3/16,0,-1/8,-1/8,
    -3/16]
private def Bk0d19At4 : Array ℚ := #[0,0,0,0,1,0,0,0,1,0,1/2,-1/4,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]
private def Bk0d19At5 : Array ℚ := #[0,0,0,0,0,1,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]
private def Bk0d19At6 : Array ℚ := #[0,0,0,0,0,0,0,1,0,0,1,1/2,0,0,0,0,0,0,0,1,0,0,1,1/2,1/2,
    1/8,3/4,1/4]
private def Bk0d19At7 : Array ℚ := #[0,0,0,0,0,0,0,0,0,1,0,1,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]
private def Bk0d19At8 : Array ℚ := #[0,0,0,0,0,0,0,0,0,0,0,0,1,0,0,0,0,0,1/2,0,-1/4,0,-3/8,
    -1/16,0,1/8,-3/8,-1/16]
private def Bk0d19At9 : Array ℚ := #[0,0,0,0,0,0,0,0,0,0,0,0,0,1,0,0,0,0,0,1/2,0,0,1/2,1/4,
    -1/4,-5/16,1/8,-1/8]
private def Bk0d19At10 : Array ℚ := #[0,0,0,0,0,0,0,0,0,0,0,0,0,0,1,0,0,0,0,0,1,0,1/2,-1/4,0,
    -1/2,1/2,-1/4]
private def Bk0d19At11 : Array ℚ := #[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,1,0,0,0,0,0,0,0,0,0,0,0,0]
private def Bk0d19At12 : Array ℚ := #[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,1,0,0,0,0,0,0,0,1,3/4,1/2,1/2]
private def Bk0d19At13 : Array ℚ := #[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,1,0,0,0,0,0,0,0,0,0,0]
private def Bk0d19At14 : Array ℚ := #[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,1,0,1,0,1,0,1]
private def Bk0d19 : Matrix (Fin 15) (Fin 28) ℚ := fun i j =>
  ((#[Bk0d19At0,Bk0d19At1,Bk0d19At2,Bk0d19At3,Bk0d19At4,Bk0d19At5,Bk0d19At6,Bk0d19At7,
    Bk0d19At8,Bk0d19At9,Bk0d19At10,Bk0d19At11,Bk0d19At12,Bk0d19At13,Bk0d19At14] : Array
      (Array ℚ))[i.val]!).getD j.val 0
private def Invk0d19At0 : Array ℚ := #[7/32,0,-1/16,0,0,0,1/32,-1/32,0,1/32,0,-1/32,1/64,-1/64,0]
private def Invk0d19At1 : Array ℚ := #[-7/32,-17/128,1/16,1/32,0,1/32,-1/32,1/32,5/128,-1/32,
    -1/32,1/32,-1/64,1/64,1/128]
private def Invk0d19At2 : Array ℚ := #[0,7/32,1/32,0,-1/16,0,-1/64,1/32,-3/32,3/64,0,3/64,
    -3/128,-1/16,1/32]
private def Invk0d19At3 : Array ℚ := #[-7/32,3/64,1/16,-1/16,0,1/16,-1/32,1/32,1/64,-1/32,
    1/16,1/32,-1/64,1/64,-3/64]
private def Invk0d19At4 : Array ℚ := #[0,-3/32,0,0,0,-1/8,0,0,-1/32,0,0,0,0,0,3/32]
private def Invk0d19At5 : Array ℚ := #[0,0,0,3/8,0,0,0,0,0,0,-1/8,0,0,0,0]
private def Invk0d19At6 : Array ℚ := #[0,0,-1/16,0,1/8,0,1/32,-1/16,0,-3/32,0,-3/32,3/64,1/8,0]
private def Invk0d19At7 : Array ℚ := #[0,3/8,0,-3/8,0,0,0,0,1/8,0,1/8,0,0,0,-1/8]
private def Invk0d19At8 : Array ℚ := #[3/32,11/128,-1/16,1/32,0,-3/32,1/32,3/32,-7/128,1/32,
    -1/32,-1/32,1/64,-5/64,5/128]
private def Invk0d19At9 : Array ℚ := #[-1/4,-7/32,5/32,0,3/16,0,-5/64,-3/32,3/32,-1/64,0,
    -1/64,1/128,1/16,-1/32]
private def Invk0d19At10 : Array ℚ := #[-5/8,3/32,1/4,0,0,1/8,-1/8,-1/8,1/32,-1/8,0,1/8,1/16,
    3/16,-3/32]
private def Invk0d19At11 : Array ℚ := #[0,0,0,-3/8,0,0,1/4,0,0,0,1/8,0,-1/8,0,0]
private def Invk0d19At12 : Array ℚ := #[1/2,0,-3/8,0,-1/4,0,3/16,1/8,0,3/16,0,-1/16,-3/32,0,0]
private def Invk0d19At13 : Array ℚ := #[0,0,1/2,0,0,0,-1/4,0,0,-1/4,0,0,1/8,0,0]
private def Invk0d19At14 : Array ℚ := #[3/2,-3/8,-1/2,3/8,0,0,0,0,-1/8,1/4,-1/8,0,0,-1/4,1/8]
private def Invk0d19 : Matrix (Fin 15) (Fin 15) ℚ := fun i j =>
  ((#[Invk0d19At0,Invk0d19At1,Invk0d19At2,Invk0d19At3,Invk0d19At4,Invk0d19At5,Invk0d19At6,
    Invk0d19At7,Invk0d19At8,Invk0d19At9,Invk0d19At10,Invk0d19At11,Invk0d19At12,
    Invk0d19At13,Invk0d19At14] : Array (Array ℚ))[i.val]!).getD j.val 0
private lemma k0d19 : (truncatedM 0 19).rank=15 := by
  rw [eqTr]; let a:=truncV 0 19
  let f:Fin 15 → Fin 65:= ![0,1,2,3,4,5,6,8,9,10,11,12,14,16,17]
  let g:Fin 15 → Fin 28:= ![0,1,2,3,4,5,7,9,12,13,14,15,16,17,21]
  refine rankCert a (a.submatrix id g) Bk0d19 f g Invk0d19 ?_ ?_
  · apply matEq; decide +kernel
  · apply matEq; decide +kernel
private def Bk0d20At0 : Array ℚ := #[1,0,0,0,0,0,-1/2,0,-1/4,0,1/8,3/16,0,0,0,0,0,0,-1/2,0,
    -1/4,0,1/8,3/16,0,0,1/8,1/16]
private def Bk0d20At1 : Array ℚ := #[0,1,0,0,0,0,1,0,1/2,0,-1/4,-3/8,0,0,0,0,0,0,1/2,0,1/4,0,
    -1/8,-3/16,0,0,-1/8,-1/16]
private def Bk0d20At2 : Array ℚ := #[0,0,1,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,-1/2,0,0,-1/2,-1/4,
    -1/4,0,-3/8,-1/16]
private def Bk0d20At3 : Array ℚ := #[0,0,0,1,0,0,1/2,0,-1/4,0,-3/8,-1/16,0,0,0,0,0,0,1/2,0,
    1/4,0,-1/8,-3/16,0,0,-1/8,-1/16]
private def Bk0d20At4 : Array ℚ := #[0,0,0,0,1,0,0,0,1,0,1/2,-1/4,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]
private def Bk0d20At5 : Array ℚ := #[0,0,0,0,0,1,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]
private def Bk0d20At6 : Array ℚ := #[0,0,0,0,0,0,0,1,0,0,1,1/2,0,0,0,0,0,0,0,1,0,0,1,1/2,1/2,
    0,3/4,1/8]
private def Bk0d20At7 : Array ℚ := #[0,0,0,0,0,0,0,0,0,1,0,1,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]
private def Bk0d20At8 : Array ℚ := #[0,0,0,0,0,0,0,0,0,0,0,0,1,0,0,0,0,0,1/2,0,-1/4,0,-3/8,
    -1/16,0,0,-3/8,-3/16]
private def Bk0d20At9 : Array ℚ := #[0,0,0,0,0,0,0,0,0,0,0,0,0,1,0,0,0,0,0,1/2,0,0,1/2,1/4,
    -1/4,0,1/8,3/16]
private def Bk0d20At10 : Array ℚ := #[0,0,0,0,0,0,0,0,0,0,0,0,0,0,1,0,0,0,0,0,1,0,1/2,-1/4,0,
    0,1/2,1/4]
private def Bk0d20At11 : Array ℚ := #[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,1,0,0,0,0,0,0,0,0,0,0,0,0]
private def Bk0d20At12 : Array ℚ := #[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,1,0,0,0,0,0,0,0,1,0,1/2,-1/4]
private def Bk0d20At13 : Array ℚ := #[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,1,0,0,0,0,0,0,0,0,0,0]
private def Bk0d20At14 : Array ℚ := #[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,1,0,1,0,0,0,0]
private def Bk0d20At15 : Array ℚ := #[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,1,0,1]
private def Bk0d20 : Matrix (Fin 16) (Fin 28) ℚ := fun i j =>
  ((#[Bk0d20At0,Bk0d20At1,Bk0d20At2,Bk0d20At3,Bk0d20At4,Bk0d20At5,Bk0d20At6,Bk0d20At7,
    Bk0d20At8,Bk0d20At9,Bk0d20At10,Bk0d20At11,Bk0d20At12,Bk0d20At13,Bk0d20At14,Bk0d20At15] :
      Array (Array ℚ))[i.val]!).getD j.val 0
private def Invk0d20At0 : Array ℚ := #[1/32,0,0,0,1/16,0,0,-1/32,0,0,0,-1/32,1/32,1/64,0,-1/64]
private def Invk0d20At1 : Array ℚ := #[-1/32,-17/128,0,1/32,-1/16,1/32,0,1/32,5/128,0,-1/32,
    1/32,-1/32,-1/64,1/128,1/64]
private def Invk0d20At2 : Array ℚ := #[3/32,7/32,0,0,-3/32,0,0,1/32,-3/32,1/16,0,3/64,-1/32,
    -5/64,1/32,1/128]
private def Invk0d20At3 : Array ℚ := #[-1/32,3/64,0,-1/16,-1/16,1/16,0,1/32,1/64,0,1/16,1/32,
    -1/32,-1/64,-3/64,1/64]
private def Invk0d20At4 : Array ℚ := #[0,-3/32,0,0,0,-1/8,0,0,-1/32,0,0,0,0,0,3/32,0]
private def Invk0d20At5 : Array ℚ := #[0,0,0,3/8,0,0,0,0,0,0,-1/8,0,0,0,0,0]
private def Invk0d20At6 : Array ℚ := #[-3/16,0,0,0,3/16,0,0,-1/16,0,-1/8,0,-3/32,1/16,5/32,0,-1/64]
private def Invk0d20At7 : Array ℚ := #[0,3/8,0,-3/8,0,0,0,0,1/8,0,1/8,0,0,0,-1/8,0]
private def Invk0d20At8 : Array ℚ := #[-3/32,11/128,0,1/32,1/16,-3/32,0,3/32,-7/128,0,-1/32,
    -1/32,1/32,-3/64,5/128,-1/64]
private def Invk0d20At9 : Array ℚ := #[7/32,-7/32,0,0,1/32,0,0,-3/32,3/32,1/16,0,-1/64,-1/32,
    -1/64,-1/32,5/128]
private def Invk0d20At10 : Array ℚ := #[1/8,3/32,0,0,-1/4,1/8,0,-1/8,1/32,0,0,1/8,0,1/16,-3/32,1/16]
private def Invk0d20At11 : Array ℚ := #[0,0,0,-3/8,0,0,1/4,0,0,0,1/8,0,-1/8,0,0,0]
private def Invk0d20At12 : Array ℚ := #[-5/8,0,0,0,1/8,0,0,1/8,0,0,0,-1/16,0,3/16,0,-3/32]
private def Invk0d20At13 : Array ℚ := #[0,0,1/2,0,0,0,-1/4,0,0,-1/4,0,0,1/8,0,0,0]
private def Invk0d20At14 : Array ℚ := #[0,-3/8,0,3/8,1/2,0,-1/4,0,-1/8,0,-1/8,0,1/8,0,1/8,-1/8]
private def Invk0d20At15 : Array ℚ := #[3/2,0,-1/2,0,-1/2,0,1/4,0,0,1/4,0,0,-1/8,-1/4,0,1/8]
private def Invk0d20 : Matrix (Fin 16) (Fin 16) ℚ := fun i j =>
  ((#[Invk0d20At0,Invk0d20At1,Invk0d20At2,Invk0d20At3,Invk0d20At4,Invk0d20At5,Invk0d20At6,
    Invk0d20At7,Invk0d20At8,Invk0d20At9,Invk0d20At10,Invk0d20At11,Invk0d20At12,
    Invk0d20At13,Invk0d20At14,Invk0d20At15] : Array (Array ℚ))[i.val]!).getD j.val 0
private lemma k0d20 : (truncatedM 0 20).rank=16 := by
  rw [eqTr]; let a:=truncV 0 20
  let f:Fin 16 → Fin 65:= ![0,1,2,3,4,5,6,8,9,10,11,12,14,16,17,20]
  let g:Fin 16 → Fin 28:= ![0,1,2,3,4,5,7,9,12,13,14,15,16,17,21,25]
  refine rankCert a (a.submatrix id g) Bk0d20 f g Invk0d20 ?_ ?_
  · apply matEq; decide +kernel
  · apply matEq; decide +kernel
private def Bk0d64At0 : Array ℚ := #[1,0,0,0,0,0,-1/2,0,-1/4,0,1/8,3/16,0,0,0,0,0,0,-1/2,0,
    -1/4,0,1/8,3/16,0,0,1/8,1/16]
private def Bk0d64At1 : Array ℚ := #[0,1,0,0,0,0,1,0,1/2,0,-1/4,-3/8,0,0,0,0,0,0,1/2,0,1/4,0,
    -1/8,-3/16,0,0,-1/8,-1/16]
private def Bk0d64At2 : Array ℚ := #[0,0,1,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,-1/2,0,0,-1/2,-1/4,
    -1/4,0,-3/8,-1/16]
private def Bk0d64At3 : Array ℚ := #[0,0,0,1,0,0,1/2,0,-1/4,0,-3/8,-1/16,0,0,0,0,0,0,1/2,0,
    1/4,0,-1/8,-3/16,0,0,-1/8,-1/16]
private def Bk0d64At4 : Array ℚ := #[0,0,0,0,1,0,0,0,1,0,1/2,-1/4,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]
private def Bk0d64At5 : Array ℚ := #[0,0,0,0,0,1,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]
private def Bk0d64At6 : Array ℚ := #[0,0,0,0,0,0,0,1,0,0,1,1/2,0,0,0,0,0,0,0,1,0,0,1,1/2,1/2,
    0,3/4,1/8]
private def Bk0d64At7 : Array ℚ := #[0,0,0,0,0,0,0,0,0,1,0,1,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]
private def Bk0d64At8 : Array ℚ := #[0,0,0,0,0,0,0,0,0,0,0,0,1,0,0,0,0,0,1/2,0,-1/4,0,-3/8,
    -1/16,0,0,-3/8,-3/16]
private def Bk0d64At9 : Array ℚ := #[0,0,0,0,0,0,0,0,0,0,0,0,0,1,0,0,0,0,0,1/2,0,0,1/2,1/4,
    -1/4,0,1/8,3/16]
private def Bk0d64At10 : Array ℚ := #[0,0,0,0,0,0,0,0,0,0,0,0,0,0,1,0,0,0,0,0,1,0,1/2,-1/4,0,
    0,1/2,1/4]
private def Bk0d64At11 : Array ℚ := #[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,1,0,0,0,0,0,0,0,0,0,0,0,0]
private def Bk0d64At12 : Array ℚ := #[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,1,0,0,0,0,0,0,0,1,0,1/2,-1/4]
private def Bk0d64At13 : Array ℚ := #[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,1,0,0,0,0,0,0,0,0,0,0]
private def Bk0d64At14 : Array ℚ := #[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,1,0,1,0,0,0,0]
private def Bk0d64At15 : Array ℚ := #[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,1,0,1]
private def Bk0d64 : Matrix (Fin 16) (Fin 28) ℚ := fun i j =>
  ((#[Bk0d64At0,Bk0d64At1,Bk0d64At2,Bk0d64At3,Bk0d64At4,Bk0d64At5,Bk0d64At6,Bk0d64At7,
    Bk0d64At8,Bk0d64At9,Bk0d64At10,Bk0d64At11,Bk0d64At12,Bk0d64At13,Bk0d64At14,Bk0d64At15] :
      Array (Array ℚ))[i.val]!).getD j.val 0
private def Invk0d64At0 : Array ℚ := #[1/32,0,0,0,1/16,0,0,-1/32,0,0,0,-1/32,1/32,1/64,0,-1/64]
private def Invk0d64At1 : Array ℚ := #[-1/32,-17/128,0,1/32,-1/16,1/32,0,1/32,5/128,0,-1/32,
    1/32,-1/32,-1/64,1/128,1/64]
private def Invk0d64At2 : Array ℚ := #[3/32,7/32,0,0,-3/32,0,0,1/32,-3/32,1/16,0,3/64,-1/32,
    -5/64,1/32,1/128]
private def Invk0d64At3 : Array ℚ := #[-1/32,3/64,0,-1/16,-1/16,1/16,0,1/32,1/64,0,1/16,1/32,
    -1/32,-1/64,-3/64,1/64]
private def Invk0d64At4 : Array ℚ := #[0,-3/32,0,0,0,-1/8,0,0,-1/32,0,0,0,0,0,3/32,0]
private def Invk0d64At5 : Array ℚ := #[0,0,0,3/8,0,0,0,0,0,0,-1/8,0,0,0,0,0]
private def Invk0d64At6 : Array ℚ := #[-3/16,0,0,0,3/16,0,0,-1/16,0,-1/8,0,-3/32,1/16,5/32,0,-1/64]
private def Invk0d64At7 : Array ℚ := #[0,3/8,0,-3/8,0,0,0,0,1/8,0,1/8,0,0,0,-1/8,0]
private def Invk0d64At8 : Array ℚ := #[-3/32,11/128,0,1/32,1/16,-3/32,0,3/32,-7/128,0,-1/32,
    -1/32,1/32,-3/64,5/128,-1/64]
private def Invk0d64At9 : Array ℚ := #[7/32,-7/32,0,0,1/32,0,0,-3/32,3/32,1/16,0,-1/64,-1/32,
    -1/64,-1/32,5/128]
private def Invk0d64At10 : Array ℚ := #[1/8,3/32,0,0,-1/4,1/8,0,-1/8,1/32,0,0,1/8,0,1/16,-3/32,1/16]
private def Invk0d64At11 : Array ℚ := #[0,0,0,-3/8,0,0,1/4,0,0,0,1/8,0,-1/8,0,0,0]
private def Invk0d64At12 : Array ℚ := #[-5/8,0,0,0,1/8,0,0,1/8,0,0,0,-1/16,0,3/16,0,-3/32]
private def Invk0d64At13 : Array ℚ := #[0,0,1/2,0,0,0,-1/4,0,0,-1/4,0,0,1/8,0,0,0]
private def Invk0d64At14 : Array ℚ := #[0,-3/8,0,3/8,1/2,0,-1/4,0,-1/8,0,-1/8,0,1/8,0,1/8,-1/8]
private def Invk0d64At15 : Array ℚ := #[3/2,0,-1/2,0,-1/2,0,1/4,0,0,1/4,0,0,-1/8,-1/4,0,1/8]
private def Invk0d64 : Matrix (Fin 16) (Fin 16) ℚ := fun i j =>
  ((#[Invk0d64At0,Invk0d64At1,Invk0d64At2,Invk0d64At3,Invk0d64At4,Invk0d64At5,Invk0d64At6,
    Invk0d64At7,Invk0d64At8,Invk0d64At9,Invk0d64At10,Invk0d64At11,Invk0d64At12,
    Invk0d64At13,Invk0d64At14,Invk0d64At15] : Array (Array ℚ))[i.val]!).getD j.val 0
private lemma k0d64 : (truncatedM 0 64).rank=16 := by
  rw [eqTr]; let a:=truncV 0 64
  let f:Fin 16 → Fin 65:= ![0,1,2,3,4,5,6,8,9,10,11,12,14,16,17,20]
  let g:Fin 16 → Fin 28:= ![0,1,2,3,4,5,7,9,12,13,14,15,16,17,21,25]
  refine rankCert a (a.submatrix id g) Bk0d64 f g Invk0d64 ?_ ?_
  · apply matEq; decide +kernel
  · apply matEq; decide +kernel
private def Bk1d4At0 : Array ℚ := #[1,1,0,1,0,0,1,0,0,0,-1/2,-1/4,1,0,0,0,0,0,1,0,0,0,-1/2,
    -1/4,0,0,-1/2,-1/4]
private def Bk1d4At1 : Array ℚ := #[0,0,1,0,0,0,0,1,0,0,1,1/2,0,1,0,0,0,-1/4,0,1,0,0,1,1/2,0,
    -1/4,1/2,0]
private def Bk1d4At2 : Array ℚ := #[0,0,0,0,1,0,0,0,1,0,1/2,-1/4,0,0,1,0,0,-1/2,0,0,1,0,1/2,
    -1/4,0,-1/2,1/2,-1/4]
private def Bk1d4At3 : Array ℚ := #[0,0,0,0,0,1,0,0,0,1,0,1,0,0,0,1,0,1,0,0,0,1,0,1,0,1,0,1]
private def Bk1d4At4 : Array ℚ := #[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,1,3/4,0,0,0,0,0,0,1,3/4,1/2,1/2]
private def Bk1d4 : Matrix (Fin 5) (Fin 28) ℚ := fun i j =>
  ((#[Bk1d4At0,Bk1d4At1,Bk1d4At2,Bk1d4At3,Bk1d4At4] : Array (Array ℚ))[i.val]!).getD j.val 0
private def Invk1d4At0 : Array ℚ := #[-1/8,0,1/8,0,-1/16]
private def Invk1d4At1 : Array ℚ := #[-1/4,1/4,-1/8,-1/16,1/8]
private def Invk1d4At2 : Array ℚ := #[-5/8,0,-1/8,1/8,3/16]
private def Invk1d4At3 : Array ℚ := #[3/2,0,0,0,-1/4]
private def Invk1d4At4 : Array ℚ := #[1/2,-1/4,1/8,-1/16,0]
private def Invk1d4 : Matrix (Fin 5) (Fin 5) ℚ := fun i j =>
  ((#[Invk1d4At0,Invk1d4At1,Invk1d4At2,Invk1d4At3,Invk1d4At4] : Array
    (Array ℚ))[i.val]!).getD j.val 0
private lemma k1d4 : (truncatedM 1 4).rank=5 := by
  rw [eqTr]; let a:=truncV 1 4
  let f:Fin 5 → Fin 65:= ![0,1,2,3,4]
  let g:Fin 5 → Fin 28:= ![0,2,4,5,16]
  refine rankCert a (a.submatrix id g) Bk1d4 f g Invk1d4 ?_ ?_
  · apply matEq; decide +kernel
  · apply matEq; decide +kernel
private def Bk1d5At0 : Array ℚ := #[1,1,0,1,0,0,1,0,0,0,-1/2,-1/4,1,0,0,0,0,0,1,0,0,0,-1/2,
    -1/4,0,0,-1/2,-1/4]
private def Bk1d5At1 : Array ℚ := #[0,0,1,0,0,0,0,1,0,0,1,1/2,0,1,0,0,0,0,0,1,0,0,1,1/2,0,0,1/2,1/4]
private def Bk1d5At2 : Array ℚ := #[0,0,0,0,1,0,0,0,1,0,1/2,-1/4,0,0,1,0,0,0,0,0,1,0,1/2,-1/4,
    0,0,1/2,1/4]
private def Bk1d5At3 : Array ℚ := #[0,0,0,0,0,1,0,0,0,1,0,1,0,0,0,1,0,0,0,0,0,1,0,1,0,0,0,0]
private def Bk1d5At4 : Array ℚ := #[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,1,0,0,0,0,0,0,0,1,0,1/2,-1/4]
private def Bk1d5At5 : Array ℚ := #[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,1,0,0,0,0,0,0,0,1,0,1]
private def Bk1d5 : Matrix (Fin 6) (Fin 28) ℚ := fun i j =>
  ((#[Bk1d5At0,Bk1d5At1,Bk1d5At2,Bk1d5At3,Bk1d5At4,Bk1d5At5] : Array (Array ℚ))[i.val]!).getD
    j.val 0
private def Invk1d5At0 : Array ℚ := #[-1/8,0,1/8,0,-1/16,0]
private def Invk1d5At1 : Array ℚ := #[1/8,1/8,-1/8,-1/16,1/16,1/32]
private def Invk1d5At2 : Array ℚ := #[1/8,-1/4,-1/8,1/8,1/16,1/16]
private def Invk1d5At3 : Array ℚ := #[0,1/2,0,0,0,-1/8]
private def Invk1d5At4 : Array ℚ := #[-5/8,1/8,1/8,-1/16,3/16,-3/32]
private def Invk1d5At5 : Array ℚ := #[3/2,-1/2,0,0,-1/4,1/8]
private def Invk1d5 : Matrix (Fin 6) (Fin 6) ℚ := fun i j =>
  ((#[Invk1d5At0,Invk1d5At1,Invk1d5At2,Invk1d5At3,Invk1d5At4,Invk1d5At5] : Array
    (Array ℚ))[i.val]!).getD j.val 0
private lemma k1d5 : (truncatedM 1 5).rank=6 := by
  rw [eqTr]; let a:=truncV 1 5
  let f:Fin 6 → Fin 65:= ![0,1,2,3,4,5]
  let g:Fin 6 → Fin 28:= ![0,2,4,5,16,17]
  refine rankCert a (a.submatrix id g) Bk1d5 f g Invk1d5 ?_ ?_
  · apply matEq; decide +kernel
  · apply matEq; decide +kernel
private def Bk1d64At0 : Array ℚ := #[1,1,0,1,0,0,1,0,0,0,-1/2,-1/4,1,0,0,0,0,0,1,0,0,0,-1/2,
    -1/4,0,0,-1/2,-1/4]
private def Bk1d64At1 : Array ℚ := #[0,0,1,0,0,0,0,1,0,0,1,1/2,0,1,0,0,0,0,0,1,0,0,1,1/2,0,0,
    1/2,1/4]
private def Bk1d64At2 : Array ℚ := #[0,0,0,0,1,0,0,0,1,0,1/2,-1/4,0,0,1,0,0,0,0,0,1,0,1/2,
    -1/4,0,0,1/2,1/4]
private def Bk1d64At3 : Array ℚ := #[0,0,0,0,0,1,0,0,0,1,0,1,0,0,0,1,0,0,0,0,0,1,0,1,0,0,0,0]
private def Bk1d64At4 : Array ℚ := #[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,1,0,0,0,0,0,0,0,1,0,1/2,-1/4]
private def Bk1d64At5 : Array ℚ := #[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,1,0,0,0,0,0,0,0,1,0,1]
private def Bk1d64 : Matrix (Fin 6) (Fin 28) ℚ := fun i j =>
  ((#[Bk1d64At0,Bk1d64At1,Bk1d64At2,Bk1d64At3,Bk1d64At4,Bk1d64At5] : Array
    (Array ℚ))[i.val]!).getD j.val 0
private def Invk1d64At0 : Array ℚ := #[-1/8,0,1/8,0,-1/16,0]
private def Invk1d64At1 : Array ℚ := #[1/8,1/8,-1/8,-1/16,1/16,1/32]
private def Invk1d64At2 : Array ℚ := #[1/8,-1/4,-1/8,1/8,1/16,1/16]
private def Invk1d64At3 : Array ℚ := #[0,1/2,0,0,0,-1/8]
private def Invk1d64At4 : Array ℚ := #[-5/8,1/8,1/8,-1/16,3/16,-3/32]
private def Invk1d64At5 : Array ℚ := #[3/2,-1/2,0,0,-1/4,1/8]
private def Invk1d64 : Matrix (Fin 6) (Fin 6) ℚ := fun i j =>
  ((#[Invk1d64At0,Invk1d64At1,Invk1d64At2,Invk1d64At3,Invk1d64At4,Invk1d64At5] : Array
    (Array ℚ))[i.val]!).getD j.val 0
private lemma k1d64 : (truncatedM 1 64).rank=6 := by
  rw [eqTr]; let a:=truncV 1 64
  let f:Fin 6 → Fin 65:= ![0,1,2,3,4,5]
  let g:Fin 6 → Fin 28:= ![0,2,4,5,16,17]
  refine rankCert a (a.submatrix id g) Bk1d64 f g Invk1d64 ?_ ?_
  · apply matEq; decide +kernel
  · apply matEq; decide +kernel
private def Bk2d0At0 : Array ℚ := #[1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1]
private def Bk2d0 : Matrix (Fin 1) (Fin 28) ℚ := fun i j =>
  ((#[Bk2d0At0] : Array (Array ℚ))[i.val]!).getD j.val 0
private def Invk2d0At0 : Array ℚ := #[1]
private def Invk2d0 : Matrix (Fin 1) (Fin 1) ℚ := fun i j =>
  ((#[Invk2d0At0] : Array (Array ℚ))[i.val]!).getD j.val 0
private lemma k2d0 : (truncatedM 2 0).rank=1 := by
  rw [eqTr]; let a:=truncV 2 0
  let f:Fin 1 → Fin 65:= ![0]
  let g:Fin 1 → Fin 28:= ![0]
  refine rankCert a (a.submatrix id g) Bk2d0 f g Invk2d0 ?_ ?_
  · apply matEq; decide +kernel
  · apply matEq; decide +kernel
private def Bk2d1At0 : Array ℚ := #[1,1,1,1,1,0,1,1,1,0,1,0,1,1,1,0,1,0,1,1,1,0,1,0,1,0,1,0]
private def Bk2d1At1 : Array ℚ := #[0,0,0,0,0,1,0,0,0,1,0,1,0,0,0,1,0,1,0,0,0,1,0,1,0,1,0,1]
private def Bk2d1 : Matrix (Fin 2) (Fin 28) ℚ := fun i j =>
  ((#[Bk2d1At0,Bk2d1At1] : Array (Array ℚ))[i.val]!).getD j.val 0
private def Invk2d1At0 : Array ℚ := #[-1/2,1/4]
private def Invk2d1At1 : Array ℚ := #[3/2,-1/4]
private def Invk2d1 : Matrix (Fin 2) (Fin 2) ℚ := fun i j =>
  ((#[Invk2d1At0,Invk2d1At1] : Array (Array ℚ))[i.val]!).getD j.val 0
private lemma k2d1 : (truncatedM 2 1).rank=2 := by
  rw [eqTr]; let a:=truncV 2 1
  let f:Fin 2 → Fin 65:= ![0,1]
  let g:Fin 2 → Fin 28:= ![0,5]
  refine rankCert a (a.submatrix id g) Bk2d1 f g Invk2d1 ?_ ?_
  · apply matEq; decide +kernel
  · apply matEq; decide +kernel
private def Bk2d64At0 : Array ℚ := #[1,1,1,1,1,0,1,1,1,0,1,0,1,1,1,0,1,0,1,1,1,0,1,0,1,0,1,0]
private def Bk2d64At1 : Array ℚ := #[0,0,0,0,0,1,0,0,0,1,0,1,0,0,0,1,0,1,0,0,0,1,0,1,0,1,0,1]
private def Bk2d64 : Matrix (Fin 2) (Fin 28) ℚ := fun i j =>
  ((#[Bk2d64At0,Bk2d64At1] : Array (Array ℚ))[i.val]!).getD j.val 0
private def Invk2d64At0 : Array ℚ := #[-1/2,1/4]
private def Invk2d64At1 : Array ℚ := #[3/2,-1/4]
private def Invk2d64 : Matrix (Fin 2) (Fin 2) ℚ := fun i j =>
  ((#[Invk2d64At0,Invk2d64At1] : Array (Array ℚ))[i.val]!).getD j.val 0
private lemma k2d64 : (truncatedM 2 64).rank=2 := by
  rw [eqTr]; let a:=truncV 2 64
  let f:Fin 2 → Fin 65:= ![0,1]
  let g:Fin 2 → Fin 28:= ![0,5]
  refine rankCert a (a.submatrix id g) Bk2d64 f g Invk2d64 ?_ ?_
  · apply matEq; decide +kernel
  · apply matEq; decide +kernel
private def Bk3d0At0 : Array ℚ := #[1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1]
private def Bk3d0 : Matrix (Fin 1) (Fin 28) ℚ := fun i j =>
  ((#[Bk3d0At0] : Array (Array ℚ))[i.val]!).getD j.val 0
private def Invk3d0At0 : Array ℚ := #[1]
private def Invk3d0 : Matrix (Fin 1) (Fin 1) ℚ := fun i j =>
  ((#[Invk3d0At0] : Array (Array ℚ))[i.val]!).getD j.val 0
private lemma k3d0 : (truncatedM 3 0).rank=1 := by
  rw [eqTr]; let a:=truncV 3 0
  let f:Fin 1 → Fin 65:= ![0]
  let g:Fin 1 → Fin 28:= ![0]
  refine rankCert a (a.submatrix id g) Bk3d0 f g Invk3d0 ?_ ?_
  · apply matEq; decide +kernel
  · apply matEq; decide +kernel
private def Bk3d64At0 : Array ℚ := #[1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1]
private def Bk3d64 : Matrix (Fin 1) (Fin 28) ℚ := fun i j =>
  ((#[Bk3d64At0] : Array (Array ℚ))[i.val]!).getD j.val 0
private def Invk3d64At0 : Array ℚ := #[1]
private def Invk3d64 : Matrix (Fin 1) (Fin 1) ℚ := fun i j =>
  ((#[Invk3d64At0] : Array (Array ℚ))[i.val]!).getD j.val 0
private lemma k3d64 : (truncatedM 3 64).rank=1 := by
  rw [eqTr]; let a:=truncV 3 64
  let f:Fin 1 → Fin 65:= ![0]
  let g:Fin 1 → Fin 28:= ![0]
  refine rankCert a (a.submatrix id g) Bk3d64 f g Invk3d64 ?_ ?_
  · apply matEq; decide +kernel
  · apply matEq; decide +kernel
/-- **Recorded dimensions.** $16,6,2,1$. -/
public def ranks : Fin 4 → ℕ := ![16,6,2,1]
/-- **Recorded first degrees.** $20,5,1,0$. -/
public def bounds : Fin 4 → ℕ := ![20,5,1,0]
private lemma full (k : Fin 4) : (sectionM k).rank=ranks k := by
  have e:sectionM k=truncatedM k 64 := by ext i j; simp [truncatedM,show i.val≤64 by omega]
  rw [e]; fin_cases k
  · exact k0d64
  · exact k1d64
  · exact k2d64
  · exact k3d64
private lemma cutoff (k : Fin 4) (d : ℕ) : (truncatedM k d).rank=ranks k ↔ bounds k≤d := by
  have mono {x y:ℕ} (le:x≤y) : (truncatedM k x).rank≤(truncatedM k y).rank := by
    let D:=Matrix.diagonal (fun i:Fin 65 => if i.val≤x then (1:ℚ) else 0)
    have e:truncatedM k x=D*truncatedM k y := by
      ext i j; simp only [D,Matrix.diagonal_mul,truncatedM]; split_ifs <;> first | omega | simp_all
    rw [e]; exact Matrix.rank_mul_le_right _ _
  have top (n:ℕ) : (truncatedM k n).rank≤ranks k := by
    rw [←full]; by_cases hn:n≤64
    · have e:=mono hn; have a:truncatedM k 64=sectionM k := by
        ext i j; simp [truncatedM,show i.val≤64 by omega]
      rwa [a] at e
    · have a:truncatedM k n=sectionM k := by ext i j; simp [truncatedM,show i.val≤n by omega]
      rw [a]
  have hi : (truncatedM k (bounds k)).rank=ranks k := by
    fin_cases k
    · exact k0d20
    · exact k1d5
    · exact k2d1
    · exact k3d0
  constructor
  · intro eq; by_contra! h; have lo := mono (show d≤bounds k-1 by omega)
    rw [eq] at lo; fin_cases k
    · change 16≤(truncatedM 0 19).rank at lo; rw [k0d19] at lo; omega
    · change 6≤(truncatedM 1 4).rank at lo; rw [k1d4] at lo; omega
    · change 2≤(truncatedM 2 0).rank at lo; rw [k2d0] at lo; omega
    · change d<0 at h; omega
  · intro h; exact le_antisymm (top d) (hi ▸ mono h)
private def basisJAt0 : Array ℚ := #[1,-1,-1,-1,-1,-1,-1,-1,0,0,0,0,0,0,0,0]
private def basisJAt1 : Array ℚ := #[0,0,0,0,1,0,0,0,0,0,0,0,0,0,0,0]
private def basisJAt2 : Array ℚ := #[0,0,0,0,0,1,0,0,0,0,-1,0,-1,0,0,0]
private def basisJAt3 : Array ℚ := #[0,1,0,0,0,0,0,0,0,0,0,0,0,0,0,0]
private def basisJAt4 : Array ℚ := #[0,0,1,0,0,0,0,0,-1,0,0,0,0,0,0,0]
private def basisJAt5 : Array ℚ := #[0,0,0,1,0,0,0,0,0,-1,0,-1,0,-1,-1,0]
private def basisJAt6 : Array ℚ := #[0,0,0,0,0,0,0,0,0,0,1,0,0,0,0,0]
private def basisJAt7 : Array ℚ := #[0,0,0,0,0,0,0,0,0,0,0,1,0,0,0,0]
private def basisJAt8 : Array ℚ := #[0,0,0,0,0,0,1,0,0,0,0,0,0,0,0,0]
private def basisJAt9 : Array ℚ := #[0,0,0,0,0,0,0,0,0,0,0,0,1,0,0,0]
private def basisJAt10 : Array ℚ := #[0,0,0,0,0,0,0,0,1,0,0,0,0,0,0,0]
private def basisJAt11 : Array ℚ := #[0,0,0,0,0,0,0,0,0,0,0,0,0,1,0,0]
private def basisJAt12 : Array ℚ := #[0,0,0,0,0,0,0,1,0,0,0,0,0,0,0,0]
private def basisJAt13 : Array ℚ := #[0,0,0,0,0,0,0,0,0,1,0,0,0,0,0,-1]
private def basisJAt14 : Array ℚ := #[0,0,0,0,0,0,0,0,0,0,0,0,0,0,1,0]
private def basisJAt15 : Array ℚ := #[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,1]
/-- **Jordan basis.** A $16\times16$ rational table; the main theorem shows that it is invertible
and that `U * basisJ = basisJ * jordan`. -/
public def basisJ : Matrix (Fin 16) (Fin 16) ℚ := fun i j =>
  ((#[basisJAt0,basisJAt1,basisJAt2,basisJAt3,basisJAt4,basisJAt5,basisJAt6,basisJAt7,
    basisJAt8,basisJAt9,basisJAt10,basisJAt11,basisJAt12,basisJAt13,basisJAt14,basisJAt15] :
      Array (Array ℚ))[i.val]!).getD j.val 0
private def inverseJAt0 : Array ℚ := #[1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1]
private def inverseJAt1 : Array ℚ := #[0,0,0,1,0,0,0,0,0,0,0,0,0,0,0,0]
private def inverseJAt2 : Array ℚ := #[0,0,0,0,1,0,0,0,0,0,1,0,0,0,0,0]
private def inverseJAt3 : Array ℚ := #[0,0,0,0,0,1,0,1,0,0,0,1,0,1,1,1]
private def inverseJAt4 : Array ℚ := #[0,1,0,0,0,0,0,0,0,0,0,0,0,0,0,0]
private def inverseJAt5 : Array ℚ := #[0,0,1,0,0,0,1,0,0,1,0,0,0,0,0,0]
private def inverseJAt6 : Array ℚ := #[0,0,0,0,0,0,0,0,1,0,0,0,0,0,0,0]
private def inverseJAt7 : Array ℚ := #[0,0,0,0,0,0,0,0,0,0,0,0,1,0,0,0]
private def inverseJAt8 : Array ℚ := #[0,0,0,0,0,0,0,0,0,0,1,0,0,0,0,0]
private def inverseJAt9 : Array ℚ := #[0,0,0,0,0,0,0,0,0,0,0,0,0,1,0,1]
private def inverseJAt10 : Array ℚ := #[0,0,0,0,0,0,1,0,0,0,0,0,0,0,0,0]
private def inverseJAt11 : Array ℚ := #[0,0,0,0,0,0,0,1,0,0,0,0,0,0,0,0]
private def inverseJAt12 : Array ℚ := #[0,0,0,0,0,0,0,0,0,1,0,0,0,0,0,0]
private def inverseJAt13 : Array ℚ := #[0,0,0,0,0,0,0,0,0,0,0,1,0,0,0,0]
private def inverseJAt14 : Array ℚ := #[0,0,0,0,0,0,0,0,0,0,0,0,0,0,1,0]
private def inverseJAt15 : Array ℚ := #[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,1]
private def inverseJ : Matrix (Fin 16) (Fin 16) ℚ := fun i j =>
  ((#[inverseJAt0,inverseJAt1,inverseJAt2,inverseJAt3,inverseJAt4,inverseJAt5,inverseJAt6,
    inverseJAt7,inverseJAt8,inverseJAt9,inverseJAt10,inverseJAt11,inverseJAt12,
    inverseJAt13,inverseJAt14,inverseJAt15] : Array (Array ℚ))[i.val]!).getD j.val 0
private def lowerBAt0 : Array ℚ := #[1,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]
private def lowerBAt1 : Array ℚ := #[6,1,0,0,0,0,0,0,0,0,0,0,0,0,0,0]
private def lowerBAt2 : Array ℚ := #[6,0,1,0,0,0,0,0,0,0,0,0,0,0,0,0]
private def lowerBAt3 : Array ℚ := #[8,4,0,1,0,0,0,0,0,0,0,0,0,0,0,0]
private def lowerBAt4 : Array ℚ := #[24,4,4,0,1,0,0,0,0,0,0,0,0,0,0,0]
private def lowerBAt5 : Array ℚ := #[12,0,4,0,1,1,0,0,0,0,0,0,0,0,0,0]
private def lowerBAt6 : Array ℚ := #[24,8,0,1,0,2,1,0,0,0,0,0,0,0,0,0]
private def lowerBAt7 : Array ℚ := #[6,0,0,0,0,2,1,1,0,0,0,0,0,0,0,0]
private def lowerBAt8 : Array ℚ := #[24,8,4,1,2,0,0,0,1,0,0,0,0,0,0,0]
private def lowerBAt9 : Array ℚ := #[24,12,0,3,0,4,2,0,-2,1,0,0,0,0,0,0]
private def lowerBAt10 : Array ℚ := #[30,5,8,0,4,2,0,0,0,0,1,0,0,0,0,0]
private def lowerBAt11 : Array ℚ := #[48,16,8,2,4,4,2,0,0,1,0,1,0,0,0,0]
private def lowerBAt12 : Array ℚ := #[8,0,4,0,2,2,0,0,0,0,0,0,1,0,0,0]
private def lowerBAt13 : Array ℚ := #[12,4,0,1/2,0,0,0,0,1/2,-1/4,0,-1/4,0,1,0,0]
private def lowerBAt14 : Array ℚ := #[48,8,8,0,4,6,2,2,0,0,1,-1,0,4,1,0]
private def lowerBAt15 : Array ℚ := #[24,0,4,0,0,4,2,2,0,0,0,0,0,4,0,1]
private def lowerB : Matrix (Fin 16) (Fin 16) ℚ := fun i j =>
  ((#[lowerBAt0,lowerBAt1,lowerBAt2,lowerBAt3,lowerBAt4,lowerBAt5,lowerBAt6,lowerBAt7,
    lowerBAt8,lowerBAt9,lowerBAt10,lowerBAt11,lowerBAt12,lowerBAt13,lowerBAt14,lowerBAt15] :
      Array (Array ℚ))[i.val]!).getD j.val 0
private def upperBAt0 : Array ℚ := #[1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1]
private def upperBAt1 : Array ℚ := #[0,-2,-2,-4,-4,-4,-4,-4,-6,-6,-6,-6,-6,-6,-6,-6]
private def upperBAt2 : Array ℚ := #[0,0,-2,0,-4,-4,-2,-4,0,-2,-4,-4,-6,-6,-4,-6]
private def upperBAt3 : Array ℚ := #[0,0,0,16,12,12,8,8,16,16,16,16,16,16,16,16]
private def upperBAt4 : Array ℚ := #[0,0,0,0,8,8,4,8,0,8,16,16,24,24,16,24]
private def upperBAt5 : Array ℚ := #[0,0,0,0,0,-2,-4,-2,0,-8,-8,-10,-8,-10,-10,-10]
private def upperBAt6 : Array ℚ := #[0,0,0,0,0,0,8,4,16,32,28,28,28,28,28,28]
private def upperBAt7 : Array ℚ := #[0,0,0,0,0,0,0,-4,-16,-16,-12,-12,-12,-12,-12,-12]
private def upperBAt8 : Array ℚ := #[0,0,0,0,0,0,0,0,16,0,-4,-4,-16,-16,-8,-16]
private def upperBAt9 : Array ℚ := #[0,0,0,0,0,0,0,0,0,-32,-32,-24,-56,-48,-32,-48]
private def upperBAt10 : Array ℚ := #[0,0,0,0,0,0,0,0,0,0,-16,-12,-32,-28,-12,-28]
private def upperBAt11 : Array ℚ := #[0,0,0,0,0,0,0,0,0,0,0,-8,0,0,0,0]
private def upperBAt12 : Array ℚ := #[0,0,0,0,0,0,0,0,0,0,0,0,-16,-12,0,-12]
private def upperBAt13 : Array ℚ := #[0,0,0,0,0,0,0,0,0,0,0,0,0,2,0,0]
private def upperBAt14 : Array ℚ := #[0,0,0,0,0,0,0,0,0,0,0,0,0,0,8,8]
private def upperBAt15 : Array ℚ := #[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,8]
private def upperB : Matrix (Fin 16) (Fin 16) ℚ := fun i j =>
  ((#[upperBAt0,upperBAt1,upperBAt2,upperBAt3,upperBAt4,upperBAt5,upperBAt6,upperBAt7,
    upperBAt8,upperBAt9,upperBAt10,upperBAt11,upperBAt12,upperBAt13,upperBAt14,upperBAt15] :
      Array (Array ℚ))[i.val]!).getD j.val 0
/-- **Jordan form.** The matrix with entry 1 at $(0,0)$ and at $(i,i+1)$ for
$i\in\{1,2,4,6,8\}$, and 0 elsewhere. -/
public def jordan : Matrix (Fin 16) (Fin 16) ℚ := fun i j =>
  if (i=0 ∧ j=0) ∨ ((i=1 ∨ i=2 ∨ i=4 ∨ i=6 ∨ i=8) ∧ i.val+1=j.val) then 1 else 0
/-- **Minor rows.** The 16 coefficient degrees of the square minor of `E` whose determinant
the main theorem computes. -/
public def detDegrees : Fin 16 → Fin 65 := ![0,1,4,3,5,8,10,16,6,11,9,14,12,2,17,20]
private lemma detWitness : (E.submatrix detDegrees id).det=2^42 := by
  have e:E.submatrix detDegrees id=lowerB*upperB := by rw [ee]; apply matEq; decide +kernel
  have lo:lowerB.IsLowerTriangular := by
    intro i j hij; have c := (by decide +kernel : ∀ i j:Fin 16,
      (if i.val < j.val then lowerB i j else 0)=0) i j
    change i.val < j.val at hij
    simpa only [ite_eq_left hij] using c
  have hi:upperB.IsUpperTriangular := by
    intro i j hij; have c := (by decide +kernel : ∀ i j:Fin 16,
      (if j.val < i.val then upperB i j else 0)=0) i j
    change j.val < i.val at hij
    simpa only [ite_eq_left hij] using c
  rw [e,Matrix.det_mul,Matrix.det_of_isLowerTriangular _ lo,Matrix.det_of_isUpperTriangular hi]
  decide +kernel
private lemma chains : U*basisJ=basisJ*jordan ∧ inverseJ*basisJ=1 ∧ basisJ*inverseJ=1 := by
  exact ⟨matEq _ _ (by decide +kernel),matEq _ _ (by decide +kernel),matEq _ _ (by decide +kernel)⟩
end
end TernarySections
open TernarySections

/-- **The finite fourth-coefficient action on ternary theta products at level 128.**
Take $\theta_t=\sum_{x\in\mathbb Z}q^{tx^2}$. For each product
$\theta_{2^a}\theta_{2^b}\theta_{2^c}$ with $0\le a\le b\le c\le5$ and $a+b+c$ even,
take the coefficients at $4^k n$ for $0\le n\le64$. There are 28 products. For
$k=0,1,2,3$ the rational spans have respective dimensions $16,6,2,1$, first attained
at degrees $20,5,1,0$. A single endomorphism $U$ on the 16-dimensional initial space
induces these four extractions by $1,U,U^2,U^3$. It satisfies $U^4=U^3$; its stable
image is a line on which it acts as the identity. The nilpotent part has one block of
size three, three of size two and six of size one. An initial square minor on 16
coefficient degrees has determinant $2^{42}$.

Source: Kevin Buzzard, *Notes on modular forms of half-integral weight*, notes dated 2 October
2013, [§14, pp. 10–11; §5, p. 4](https://www.ma.imperial.ac.uk/~buzzard/maths/research/notes/modular_forms_of_half_integral_weight.pdf#page=11). -/
public theorem the_finite_fourth_coefficient_action_on_ternary_theta_products_at_level_128 :
    (∀ t:Fin 6 × Fin 6 × Fin 6,t.1≤t.2.1 ∧ t.2.1≤t.2.2 ∧ (t.1.val+t.2.1.val+t.2.2.val)%2=0 ↔
      ∃! i,triples i=t) ∧
    (∀ (a:Fin 6) (r:ℕ),2^a.val*r^2≤4096 ↔ r≤bound a) ∧
    Function.Injective E.mulVec ∧ (∀ k:Fin 4,sectionM k=E*(U^k.val*C0)) ∧ U^4=U^3 ∧
    (∀ k:Fin 4,(sectionM k).rank=ranks k) ∧ (∀ (k:Fin 4) (d:ℕ),(truncatedM k d).rank=ranks k
      ↔ bounds k≤d) ∧
    (E.submatrix detDegrees id).det=2^42 ∧ U*basisJ=basisJ*jordan ∧
    ∃ C:Matrix (Fin 16) (Fin 16) ℚ,C*basisJ=1 ∧ basisJ*C=1 := by
  refine ⟨?_,limit,faithful,desc,?_,full,cutoff,detWitness,chains.1,inverseJ,chains.2⟩
  · rintro ⟨a,b,c⟩
    exact (by decide +kernel : ∀ a b c:Fin 6,a≤b ∧ b≤c ∧ (a.val+b.val+c.val)%2=0 ↔
      ∃ i:Fin 28,triples i=(a,b,c) ∧ ∀ j:Fin 28,triples j=(a,b,c) → j=i) a b c
  · rw [show (4:ℕ)=(4:Fin 5).val by decide,up,show (3:ℕ)=(3:Fin 5).val by decide,up]
    exact matEq _ _ (by decide +kernel)
end MetaMathlibExt
