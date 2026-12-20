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

/-! # A quadratic with two roots over a cubic residue field -/

namespace MetaMathlibExt
open Polynomial
local instance trotqmtcptsmoInst1 : Fact (Nat.Prime 3) := ⟨by decide⟩
private abbrev F := ZMod 3
private noncomputable abbrev P : F[X] := X^3+X^2-1
private abbrev K := AdjoinRoot P
private noncomputable abbrev t := AdjoinRoot.root P

private lemma degreeP : P.natDegree=3 := by dsimp [P]; compute_degree!
private lemma ir : Irreducible P := by
  apply irreducible_of_degree_le_three_of_not_isRoot
  · rw [degreeP]; decide
  · intro x; change P.eval x≠0; simp only [P,eval_add,eval_sub,eval_pow,eval_X,eval_one]
    revert x; decide +kernel
local instance trotqmtcptsmoInst2 : Fact (Irreducible P) := ⟨ir⟩
local instance trotqmtcptsmoInst3 : CharP K 3 :=
  charP_of_injective_algebraMap (algebraMap F K).injective 3
private lemma size : Nat.card K=27 := by
  have mon : P.Monic := by dsimp [P]; monicity!
  let _ := mon.finite_adjoinRoot
  rw [Module.natCard_eq_pow_finrank (K:=F),(AdjoinRoot.powerBasis mon.ne_zero).finrank,
    AdjoinRoot.powerBasis_dim,degreeP,Nat.card_eq_fintype_card,ZMod.card]; decide

open scoped Classical in
/-- **The quadratic over the residue field of the cubic has exactly two explicit roots.**
For $t$ the residue of $T$ modulo $T^3+T^2-1$ in characteristic three, the discriminant
of $x^2+tx+t+1$ has quadratic character $+1$. Its roots are exactly $t^2+2t+2$ and $2t^2+1$.

Source: K. Conrad, [*Quadratic reciprocity in odd characteristic*](https://kconrad.math.uconn.edu/blurbs/ugradnumthy/QRcharp.pdf),
Example 4.1, p. 7 (the cardinality 27 is derived here). -/
public theorem two_roots_of_the_quadratic_modulo_t_cubed_plus_t_squared_minus_one :
    let P : (ZMod 3)[X] := X^3+X^2-1; let t := AdjoinRoot.root P
    Irreducible P ∧ Nat.card (AdjoinRoot P)=27 ∧
    quadraticCharFun _ (t^2-t-1)=1 ∧
    ∀ x : AdjoinRoot P, x^2+t*x+t+1=0 ↔ x=t^2+2*t+2 ∨ x=2*t^2+1 := by
  classical
  have H : t^3+t^2-1=0 := by
    simpa only [P,map_add,map_sub,map_pow,map_one,AdjoinRoot.mk_X] using (AdjoinRoot.mk_self (f:=P))
  have C : (3:K)=0 := CharP.cast_eq_zero K 3
  let a := t^2+2*t+2; let b := 2*t^2+1
  have sum : a+b= -t := by dsimp [a,b]; linear_combination (1+t+t^2)*C
  have prod : a*b=t+1 := by dsimp [a,b]; linear_combination (2+2*t)*H + (1+t+t^2)*C
  have disc : (a-b)^2=t^2-t-1 := by
    dsimp [a,b]; linear_combination (-5+t)*H + (-1+2*t+2*t^2)*C
  have nz : t^2-t-1≠0 := by
    let f : F[X] := X^2-X-1
    have dg : f.natDegree=2 := by dsimp [f]; compute_degree!
    have ne : f≠0 := by intro Z; rw [Z,natDegree_zero] at dg; contradiction
    have M : P.Monic := by dsimp [P]; monicity!
    have N := AdjoinRoot.mk_ne_zero_of_natDegree_lt M ne
      (lt_of_eq_of_lt dg (by rw [degreeP]; decide))
    simpa only [f,map_sub,map_pow,map_one,AdjoinRoot.mk_X] using N
  have sq : IsSquare (t^2-t-1) := ⟨a-b,by rw [← pow_two,disc]⟩
  refine ⟨ir,size,by simp only [quadraticCharFun,ite_eq_right nz,ite_eq_left sq],?_⟩
  intro x; change _ ↔ x=a ∨ x=b
  rw [show x^2+t*x+t+1=(x-a)*(x-b) by linear_combination x*sum-prod]
  rw [mul_eq_zero,sub_eq_zero,sub_eq_zero]

end MetaMathlibExt
