/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.RingTheory.AdjoinRoot
public import Mathlib.Data.ZMod.Basic
import Mathlib.Algebra.Polynomial.SpecificDegree
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Tactic.ComputeDegree
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum

/-!
# Reciprocal quadratic nonresidues over the field of three elements

## References

* F. Lemmermeyer, [*Elementary Number Theory*, Midterm II solutions](http://www.fen.bilkent.edu.tr/~franz/nt/mid2a.pdf),
  Spring 2005, problem 7, p. 3.
-/

namespace MetaMathlibExt
open Polynomial AdjoinRoot
private noncomputable abbrev P : (ZMod 3)[X] := X^2+1
private noncomputable abbrev Q : (ZMod 3)[X] := X^3-X+1

private lemma nonsquare {f : (ZMod 3)[X]} (hf : Irreducible f) (k : ℕ) (z : AdjoinRoot f)
    (hc : 3 ^ f.natDegree = 2 * k + 1) (hk : 0 < k) (hz : z ^ k = -1) : ¬ IsSquare z := by
  classical
  let : Fact (Irreducible f) := ⟨hf⟩
  let e := (powerBasisAux hf.ne_zero).equivFun.toEquiv
  let : Fintype (AdjoinRoot f) := Fintype.ofEquiv _ e.symm
  have card : Fintype.card (AdjoinRoot f)=2*k+1 := by
    rw [Fintype.card_congr e,Fintype.card_fun,Fintype.card_fin,ZMod.card,hc]
  have neg_ne : (-1:AdjoinRoot f)≠1 := by
    intro h; apply (by decide : (-1:ZMod 3)≠1); apply (of f).injective; simpa using h
  rintro ⟨a,rfl⟩; by_cases ha : a=0
  · subst a; simp [zero_pow hk.ne'] at hz
  · have H := FiniteField.pow_card_sub_one_eq_one a ha
    rw [card,show 2*k+1-1=2*k by omega,pow_mul,sq] at H
    exact neg_ne (hz.symm.trans H)

/-- **A quadratic and a cubic over three are nonsquares modulo one another.**
Let $P=X^2+1$ and $Q=X^3-X+1$ over the field of three elements. Both polynomials are
irreducible. In the residue field modulo $P$, the fourth power of $Q$ is $-1$; modulo $Q$,
the thirteenth power of $P$ is $-1$. Neither residue is a square in its respective field.

Source: F. Lemmermeyer, [*Elementary Number Theory*, Midterm II solutions](http://www.fen.bilkent.edu.tr/~franz/nt/mid2a.pdf),
problem 7, p. 3, gives both irreducibility checks and both quadratic nonresidue computations. -/
public theorem reciprocal_nonsquares_f3_quadratic_cubic :
    let p : (ZMod 3)[X] := X^2+1
    let q : (ZMod 3)[X] := X^3-X+1
    Irreducible p ∧ Irreducible q ∧ (mk p q)^4= -1 ∧ (mk q p)^13= -1 ∧
      ¬IsSquare (mk p q) ∧ ¬IsSquare (mk q p) := by
  have dp : P.natDegree=2 := by dsimp [P]; compute_degree!
  have dq : Q.natDegree=3 := by dsimp [Q]; compute_degree!
  have hp : Irreducible P := by
    apply irreducible_of_degree_le_three_of_not_isRoot (by rw [dp]; decide)
    intro x; simp only [IsRoot,P,eval_add,eval_pow,eval_X,eval_one]
    exact (show ∀ t : ZMod 3, t^2+1≠0 by decide) x
  have hq : Irreducible Q := by
    apply irreducible_of_degree_le_three_of_not_isRoot (by rw [dq]; decide)
    intro x; simp only [IsRoot,Q,eval_add,eval_sub,eval_pow,eval_X,eval_one]
    exact (show ∀ t : ZMod 3, t^3-t+1≠0 by decide) x
  have char3 (f : (ZMod 3)[X]) : (3:AdjoinRoot f)=0 := by
    simpa only [map_ofNat,map_zero] using congrArg (of f) (by decide : (3:ZMod 3)=0)
  have H : (mk P Q)^4= -1 := by
    let t := root P
    have rel : t^2+1=0 := by simpa only [P,map_add,map_pow,mk_X,map_one] using (mk_self (f:=P))
    change (mk P (X^3-X+1))^4 = -1; rw [map_add,map_sub,map_pow,mk_X,map_one]
    change (t^3-t+1)^4= -1
    have he : t^3-t+1=t+1 := by linear_combination t*rel-t*char3 P
    rw [he]; linear_combination (t^2+4*t+5)*rel-char3 P
  have G : (mk Q P)^13= -1 := by
    let t := root Q
    have rel : t^3-t+1=0 := by
      simpa only [Q,map_add,map_sub,map_pow,mk_X,map_one] using (mk_self (f:=Q))
    change (mk Q (X^2+1))^13 = -1; rw [map_add,map_pow,mk_X,map_one]
    change (t^2+1)^13= -1
    have h2 : (t^2+1)^2=1-t := by linear_combination t*rel+t^2*char3 Q
    have h3 : (t^2+1)^3=t^2+t-1 := by
      rw [pow_succ,h2]; linear_combination -rel+(1-t)*char3 Q
    have h6 : (t^2+1)^6= -1-t := by
      rw [show 6=3+3 by decide,pow_add,h3]; linear_combination (2+t)*rel
    have h12 : (t^2+1)^12=t^2-t+1 := by
      rw [show 12=6+6 by decide,pow_add,h6]; linear_combination t*char3 Q
    rw [show 13=12+1 by decide,pow_add,h12,pow_one]
    linear_combination (t-1)*rel+(1-t+t^2)*char3 Q
  exact ⟨hp,hq,H,G,nonsquare hp 4 _ (by rw [dp]; decide) (by decide) H,
    nonsquare hq 13 _ (by rw [dq]; decide) (by decide) G⟩

end MetaMathlibExt
