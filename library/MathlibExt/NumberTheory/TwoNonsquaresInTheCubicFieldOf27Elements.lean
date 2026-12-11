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

/-! # Two nonsquares in a cubic residue field of order 27 -/

namespace MetaMathlibExt
open Polynomial
local instance tnitcfo2eInst1 : Fact (Nat.Prime 3) := ⟨by decide⟩
private abbrev F := ZMod 3
private noncomputable abbrev P : F[X] := X^3-X+1
private abbrev K := AdjoinRoot P
private noncomputable abbrev t := AdjoinRoot.root P

private lemma degreeP : P.natDegree=3 := by dsimp [P]; compute_degree!
private lemma ir : Irreducible P := by
  apply irreducible_of_degree_le_three_of_not_isRoot
  · rw [degreeP]; decide
  · intro x; change P.eval x≠0; simp only [P,eval_add,eval_sub,eval_pow,eval_X,eval_one]
    revert x; decide +kernel
local instance tnitcfo2eInst2 : Fact (Irreducible P) := ⟨ir⟩
local instance tnitcfo2eInst3 : CharP K 3 :=
  charP_of_injective_algebraMap (algebraMap F K).injective 3
private lemma size : Nat.card K=27 := by
  have mon : P.Monic := by dsimp [P]; monicity!
  let _ := mon.finite_adjoinRoot
  rw [Module.natCard_eq_pow_finrank (K:=F),(AdjoinRoot.powerBasis mon.ne_zero).finrank,
    AdjoinRoot.powerBasis_dim,degreeP,Nat.card_eq_fintype_card,ZMod.card]; decide

open scoped Classical in
private lemma negative {x : K} (h : x ^ 13 = -1) : quadraticCharFun K x= -1 := by
  classical
  have : Finite K := Nat.finite_of_card_ne_zero (by rw [size]; decide)
  let _ := Fintype.ofFinite K
  have card : Fintype.card K=27 := Nat.card_eq_fintype_card (α:=K) ▸ size
  let _ : Fact (2 < 3) := ⟨by decide⟩
  have N : (-1:K)≠1 := CharP.neg_one_ne_one K 3
  have nz : x≠0 := by rintro rfl; norm_num at h
  have notSq : ¬IsSquare x := by
    rintro ⟨y,rfl⟩; have ny : y≠0 := by rintro rfl; simp at nz
    have E := FiniteField.pow_card_sub_one_eq_one y ny; rw [card] at E
    have S : (y*y)^13=y^(27-1) := by ring
    exact N (h.symm.trans (S.trans E))
  simp [quadraticCharFun,nz,notSq]

open scoped Classical in
/-- **Two nonsquares in the cubic field of order twenty-seven.**
Both $t$ and $t^2+1$ are nonsquares for $t^3-t+1=0$. The reciprocal descent for the second
symbol takes remainders $T+1$ and $2$, at moduli $T^2+1$ and $T+1$.

Source: K. Conrad, [*Quadratic reciprocity in odd characteristic*](https://kconrad.math.uconn.edu/blurbs/ugradnumthy/QRcharp.pdf),
Examples 2.4 and 2.6, pp. 2–3. -/
public theorem two_nonsquares_in_the_cubic_field_of_27_elements :
    let P : (ZMod 3)[X] := X^3-X+1; let t := AdjoinRoot.root P
    Irreducible P ∧ Nat.card (AdjoinRoot P)=27 ∧
    t^13= -1 ∧ (t^2+1)^13= -1 ∧ quadraticCharFun _ t= -1 ∧ quadraticCharFun _ (t^2+1)= -1 ∧
    P %ₘ (X^2+1) = X+1 ∧ ((X^2+1) %ₘ (X+1) : (ZMod 3)[X]) = 2 := by
  classical
  have H : t^3-t+1=0 := by
    simpa only [P,map_add,map_sub,map_pow,map_one,AdjoinRoot.mk_X] using (AdjoinRoot.mk_self (f:=P))
  have C : (3:K)=0 := CharP.cast_eq_zero K 3
  have a3 : (t)^3=-1+t := by
    linear_combination (1)*H
  have a6 : (t)^6=1+t+t^2 := by
    rw [show 6=3*2 by decide,pow_mul,a3]
    linear_combination (-t)*C
  have a13 : (t)^13=-1 := by
    rw [show 13=6*2+1 by decide,pow_succ,pow_mul,a6]
    linear_combination (4+2*t+t^2)*H + (-1+t+t^2)*C
  have b3 : (1+t^2)^3=-1+t+t^2 := by
    linear_combination (-1+4*t+t^3)*H + (1-2*t+2*t^2)*C
  have b6 : (1+t^2)^6=-1-t := by
    rw [show 6=3*2 by decide,pow_mul,b3]
    linear_combination (2+t)*H
  have b13 : (1+t^2)^13=-1 := by
    rw [show 13=6*2+1 by decide,pow_succ,pow_mul,b6]
    linear_combination (2+t)*H + (t+t^2)*C
  rw [add_comm 1 (t^2)] at b13
  refine ⟨ir,size,a13,b13,negative a13,negative b13,?_,?_⟩
  · have mon : (X^2+1:F[X]).Monic := by monicity!
    have D : X^2+1 ∣ P-(X+1) := by
      refine ⟨X,?_⟩; dsimp [P]; linear_combination -X*(CharP.cast_eq_zero F[X] 3)
    rw [modByMonic_eq_of_dvd_sub mon D]; apply (modByMonic_eq_self_iff mon).mpr
    have d : (X^2+1:F[X]).degree=2 := by compute_degree!
    rw [d]; compute_degree!
  · have mon : (X+1:F[X]).Monic := monic_X_add_C 1
    have D : X+1 ∣ (X^2+1:F[X])-2 := ⟨X-1,by ring⟩
    rw [modByMonic_eq_of_dvd_sub mon D]; apply (modByMonic_eq_self_iff mon).mpr
    have d : (X+1:F[X]).degree=1 := by compute_degree!
    rw [d]; compute_degree!

end MetaMathlibExt
