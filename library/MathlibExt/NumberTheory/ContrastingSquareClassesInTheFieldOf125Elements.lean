/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.RingTheory.AdjoinRoot
public import Mathlib.NumberTheory.LegendreSymbol.QuadraticChar.Basic
import Mathlib.Algebra.Polynomial.SpecificDegree
import Mathlib.Algebra.CharP.Algebra
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Tactic.ComputeDegree
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-! # Contrasting square classes over the field of five elements -/

namespace MetaMathlibExt
open Polynomial
local instance cscitfo1eInst1 : Fact (Nat.Prime 5) := ⟨by decide⟩
private abbrev F := ZMod 5
private noncomputable abbrev P : F[X] := X^3+X+1
private abbrev K := AdjoinRoot P
private noncomputable abbrev t := AdjoinRoot.root P

private lemma degreeP : P.natDegree=3 := by dsimp [P]; compute_degree!
private lemma ir : Irreducible P := by
  apply irreducible_of_degree_le_three_of_not_isRoot
  · rw [degreeP]; decide
  · intro x; change P.eval x≠0; simp only [P,eval_add,eval_pow,eval_X,eval_one]
    revert x; decide +kernel
local instance cscitfo1eInst2 : Fact (Irreducible P) := ⟨ir⟩
local instance cscitfo1eInst3 : CharP K 5 :=
  charP_of_injective_algebraMap (algebraMap F K).injective 5
private lemma size : Nat.card K=125 := by
  have mon : P.Monic := by dsimp [P]; monicity!
  let _ := mon.finite_adjoinRoot
  rw [Module.natCard_eq_pow_finrank (K:=F),(AdjoinRoot.powerBasis mon.ne_zero).finrank,
    AdjoinRoot.powerBasis_dim,degreeP,Nat.card_eq_fintype_card,ZMod.card]; decide

open scoped Classical in
private lemma negative {x : K} (h : x ^ 62 = -1) : quadraticCharFun K x= -1 := by
  classical
  have : Finite K := Nat.finite_of_card_ne_zero (by rw [size]; decide)
  let _ := Fintype.ofFinite K
  have card : Fintype.card K=125 := Nat.card_eq_fintype_card (α:=K) ▸ size
  let _ : Fact (2 < 5) := ⟨by decide⟩
  have N : (-1:K)≠1 := CharP.neg_one_ne_one K 5
  have nz : x≠0 := by rintro rfl; norm_num at h
  have notSq : ¬IsSquare x := by
    rintro ⟨y,rfl⟩; have ny : y≠0 := by rintro rfl; simp at nz
    have E := FiniteField.pow_card_sub_one_eq_one y ny; rw [card] at E
    have S : (y*y)^62=y^(125-1) := by ring
    exact N (h.symm.trans (S.trans E))
  simp [quadraticCharFun,nz,notSq]

open scoped Classical in
/-- **Contrasting square classes in the field of 125 elements.**
At the residue of $T$ modulo $T^3+T+1$, the quadratic $T^2+3T+3$ is a nonsquare.
The other quadratic $2T^2+1$ is a square, with root $3T^2+3T+2$.

Source: K. Conrad, [*Quadratic reciprocity in odd characteristic*](https://kconrad.math.uconn.edu/blurbs/ugradnumthy/QRcharp.pdf),
Examples 3.1 and 3.2, p. 6 (the cardinality 125 is derived here). -/
public theorem contrasting_square_classes_in_the_field_of_125_elements :
    let P : (ZMod 5)[X] := X^3+X+1; let t := AdjoinRoot.root P
    Irreducible P ∧ Nat.card (AdjoinRoot P)=125 ∧
    quadraticCharFun _ (t^2+3*t+3)= -1 ∧ quadraticCharFun _ (2*t^2+1)=1 ∧
    (3*t^2+3*t+2)^2=2*t^2+1 := by
  classical
  have H : t^3+t+1=0 := by
    simpa only [P,map_add,map_sub,map_pow,map_one,AdjoinRoot.mk_X] using (AdjoinRoot.mk_self (f:=P))
  have C : (5:K)=0 := CharP.cast_eq_zero K 5
  have a3 : (3+3*t+t^2)^3=1-t^2 := by
    linear_combination (71+35*t+9*t^2+t^3)*H + (-9-5*t+13*t^2)*C
  have a7 : (3+3*t+t^2)^7=-2-2*t+2*t^2 := by
    rw [show 7=3*2+1 by decide,pow_succ,pow_mul,a3]
    linear_combination (-10+3*t^2+t^3)*H + (3+3*t-2*t^2)*C
  have a15 : (3+3*t+t^2)^15=-2+2*t+2*t^2 := by
    rw [show 15=7*2+1 by decide,pow_succ,pow_mul,a7]
    linear_combination (-36-20*t+4*t^2+4*t^3)*H + (10+18*t+6*t^2)*C
  have a31 : (3+3*t+t^2)^31=2 := by
    rw [show 31=15*2+1 by decide,pow_succ,pow_mul,a15]
    linear_combination (-20+28*t+20*t^2+4*t^3)*H + (6-4*t-16*t^2)*C
  have a62 : (3+3*t+t^2)^62=-1 := by
    rw [show 62=31*2 by decide,pow_mul,a31]
    linear_combination (1)*C
  have root : (3*t^2+3*t+2)^2=2*t^2+1 := by
    linear_combination (18+9*t)*H + (-3-3*t+2*t^2)*C
  have nz : 2*t^2+1≠0 := by
    let f : F[X] := 2*X^2+1
    have dg : f.natDegree=2 := by dsimp [f]; compute_degree!
    have ne : f≠0 := by intro Z; rw [Z,natDegree_zero] at dg; contradiction
    have M : P.Monic := by dsimp [P]; monicity!
    have N := AdjoinRoot.mk_ne_zero_of_natDegree_lt M ne
      (lt_of_eq_of_lt dg (by rw [degreeP]; decide))
    simpa only [f,map_add,map_ofNat,map_mul,map_pow,map_one,AdjoinRoot.mk_X] using N
  have sq : IsSquare (2*t^2+1) := ⟨3*t^2+3*t+2,by rw [← pow_two,root]⟩
  rw [show 3+3*t+t^2=t^2+3*t+3 by ring] at a62
  exact ⟨ir,size,negative a62,by simp only [quadraticCharFun,ite_eq_right nz,ite_eq_left sq],root⟩

end MetaMathlibExt
