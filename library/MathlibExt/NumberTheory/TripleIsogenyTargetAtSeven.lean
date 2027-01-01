/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.AlgebraicGeometry.EllipticCurve.Affine.Point
public import Mathlib.FieldTheory.IsAlgClosed.Basic
public import Mathlib.Algebra.Field.ZMod
public import Mathlib.Algebra.Polynomial.SpecificDegree
import Mathlib.Tactic

namespace MetaMathlibExt
namespace SevenKernels
open Polynomial WeierstrassCurve WeierstrassCurve.Affine
noncomputable section
public abbrev k := ZMod 7
public local instance primeSeven : Fact (Nat.Prime 7) := ⟨by decide⟩
@[expose] public def W (R : Type*) [CommRing R] : WeierstrassCurve R := ⟨0,0,0,0,-1⟩
public def quartic : k[X] := X^4+5*X^3+6*X^2+X
private lemma modular : quartic=X*(X-3)^3 := by
  have p : (7:k[X])=0 := by
    simpa only [map_ofNat,map_zero] using congrArg (C (R:=k)) (by decide +kernel : (7:k)=0)
  unfold quartic; linear_combination (2*X^3-3*X^2+4*X)*p
private lemma irreducible : Irreducible (X^3-4 : k[X]) := by
  apply irreducible_of_degree_le_three_of_not_isRoot
  · have d : (X^3-4 : k[X]).natDegree=3 := by compute_degree!
    rw [d]; decide
  · intro x; simp only [IsRoot.def,eval_sub,eval_pow,eval_X,eval_ofNat]; revert x; decide +kernel
variable {K : Type*} [Field K] [CharP K 7]
private lemma characteristic : (7:K)=0 := by exact_mod_cast CharP.cast_eq_zero K 7
private lemma two : (2:K)≠0 := by
  exact_mod_cast (fun h => (by decide : ¬7 ∣ 2) ((CharP.cast_eq_zero_iff K 7 2).mp h))
private lemma three : (3:K)≠0 := by
  exact_mod_cast (fun h => (by decide : ¬7 ∣ 3) ((CharP.cast_eq_zero_iff K 7 3).mp h))
private lemma torsion [DecidableEq K] (x y : K) (h : (W K).toAffine.Nonsingular x y) :
    3 • (Point.some x y h)=0 ↔ x=0 ∨ x^3=4 := by
  let P := (Point.some x y h); let E := (W K).toAffine
  have he : y^2=x^3-1 := by simpa [equation_iff,W,sub_eq_add_neg] using h.1
  change 3 • P=0 ↔ _
  rw [show 3 • P=2 • P+P by rw [show 3=2+1 by decide,add_nsmul,one_nsmul],
    add_eq_zero_iff_eq_neg,two_nsmul]
  by_cases z : y=0
  · have ny : y=E.negY x y := by simp [E,W,negY,z]
    change Point.some _ _ h+Point.some _ _ h= -Point.some _ _ h ↔ _
    rw [Point.add_self_of_Y_eq ny,Point.neg_some]; constructor
    · intro e; exact False.elim (Point.some_ne_zero _ e.symm)
    · intro hx; rw [z] at he; rcases hx with hx|hx
      · rw [hx] at he; norm_num at he
      · rw [hx] at he; exact False.elim (three (K:=K) (by linear_combination -he))
  · have den : 2*y≠0 := mul_ne_zero two z
    have ny : y≠E.negY x y := by intro e; apply den; dsimp [E,W,negY] at e; linear_combination e
    change Point.some _ _ h+Point.some _ _ h= -Point.some _ _ h ↔ _
    rw [Point.add_self_of_Y_ne ny,Point.neg_some,Point.some.injEq,slope_of_Y_ne rfl ny]
    let l := 3*x^2/(2*y)
    have eq : (3*x^2+2*E.a₂*x+E.a₄-E.a₁*y)/(y-E.negY x y)=l := by dsimp [l,E,W,negY]; ring
    change E.addX x x _=x ∧ E.addY x x y _=E.negY x y ↔ _; rw [eq]
    have ex : E.addX x x l=x ↔ l^2=3*x := by
      dsimp [addX,E,W]; constructor <;> intro e <;> linear_combination e
    have sl : l*(2*y)=3*x^2 := div_mul_cancel₀ _ den
    have eq2 : (l^2-3*x)*(2*y)^2= -3*x*(x^3-4) := by linear_combination (l*(2*y)+3*x^2)*sl-12*x*he
    constructor
    · rintro ⟨e,_⟩; rw [ex] at e; rw [e,sub_self,zero_mul] at eq2
      rcases mul_eq_zero.mp eq2.symm with A|A
      · exact Or.inl ((mul_eq_zero.mp A).resolve_left (neg_ne_zero.mpr three))
      · exact Or.inr (sub_eq_zero.mp A)
    · intro h; have z : -3*x*(x^3-4)=0 := by rcases h with h|h <;> rw [h] <;> ring
      rw [z] at eq2
      have e := ex.mpr (sub_eq_zero.mp ((mul_eq_zero.mp eq2).resolve_right (pow_ne_zero _ den)))
      refine ⟨e,?_⟩; unfold addY negAddY; rw [e]; simp [E,W,negY]
/-- Over a field of characteristic seven, when a³=4 and i²=−1, these are the eight nonzero
three-torsion points of y²=x³−1. -/
public def pts [DecidableEq K] (a i : K) : Finset (K×K) := { (0,i),(0,-i),(a,2*i),(a,-(2*i)),
    (2*a,2*i),(2*a,-(2*i)),(4*a,2*i),(4*a,-(2*i)) }
private lemma split3 (a x : K) (h : a ^ 3 = 4) : x ^ 3 = 4 ↔ x = a ∨ x = 2 * a ∨ x = 4 * a := by
  have e : (x-a)*(x-2*a)*(x-4*a)=x^3-4 := by
    linear_combination (-a*x^2+2*a^2*x-a^3)*characteristic (K:=K)-h
  rw [←sub_eq_zero,←e]; simp [mul_eq_zero,sub_eq_zero,or_assoc]
private lemma full [DecidableEq K] (a i : K) (ha : a ^ 3 = 4) (hi : i ^ 2 = -1) (x y : K) :
    (x,y)∈pts a i ↔ y^2=x^3-1 ∧ (x=0 ∨ x^3=4) := by
  have sq : (2*i)^2=(3:K) := by linear_combination 4*hi-characteristic (K:=K)
  simp only [pts,Finset.mem_insert,Finset.mem_singleton,Prod.mk.injEq]
  constructor
  · have h2 : (2*a)^3=4 := by linear_combination 8*ha+4*characteristic (K:=K)
    have h4 : (4*a)^3=4 := by linear_combination 64*ha+36*characteristic (K:=K)
    intro h; rcases h with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,
      rfl⟩|⟨rfl,rfl⟩ <;> simp [ha,hi,sq,h2,h4] <;> ring
  · rintro ⟨e,h|h⟩
    · subst x; simp at e; have q : y^2=i^2 := e.trans hi.symm
      rcases sq_eq_sq_iff_eq_or_eq_neg.mp q with h|h <;> tauto
    · rw [h] at e; have q : y^2=(2*i)^2 := by linear_combination e-sq
      rcases (split3 a x ha).mp h with h|h|h <;> rcases sq_eq_sq_iff_eq_or_eq_neg.mp q with
        l|l <;> tauto
public def jquot (x : K) := (1728*(4*(5*x^2)^3))/(4*(5*x^2)^3+27*(-1:K)^2)
private lemma jvalues (x : K) (h : x ^ 3 = 4) : jquot x = 3 := by
  have z : x^6=16 := by rw [show (6:ℕ)=3*2 by decide,pow_mul,h]; norm_num
  have a : 4*(5*x^2)^3=(6:K) := by linear_combination 500*z+1142*characteristic (K:=K)
  have d : 4*(5*x^2)^3+27*(-1:K)^2=(5:K) := by rw [a]; linear_combination 4*characteristic (K:=K)
  have nz : (5:K)≠0 := by
    exact_mod_cast (fun e => (by decide : ¬7 ∣ 5) ((CharP.cast_eq_zero_iff K 7 5).mp e))
  rw [jquot,d,a,div_eq_iff nz]; linear_combination 1479*characteristic (K:=K)
end
end SevenKernels
open SevenKernels WeierstrassCurve.Affine Polynomial
attribute [local instance] SevenKernels.primeSeven

/-- **Three conjugate kernels with one rational quotient invariant over seven.**
The curve E: y²=x³−1 over 𝔽₇ has four points and j=0. Its monic three-division equation
is x(x³−4)=0 with x³−4 irreducible. Write a³=4 and i²=−1. The eight nonzero three-torsion
points are (0,±i) and (r,±2i) with r=a,2a,4a. Frobenius sends a to 2a and i to −i. It has
one orbit of size two and one of size six on these points; on their lines, the lengths are
one and three. The splitting field is the compositum of the cubic for a and the quadratic for i.

For a kernel abscissa r the short Vélu equations give y²=x³+5r²x−1. The quotient invariant
is 0 for r=0 and 3 for each r³=4. Correspondingly Φ₃(0,T)=T⁴+5T³+6T²+T=T(T−3)³.
Thus the rational invariant 3 comes from three conjugate lines, none defined over 𝔽₇.
The quotient interpretation uses Vélu’s formula; the Frobenius and torsion tests are explicit.

Source: René Schoof, *Counting points on elliptic curves over finite fields*,
[§6, pp. 236,238–239](https://reneschoof.github.io/ctg.pdf#page=20). -/
public theorem three_conjugate_kernels_with_one_rational_quotient_invariant_over_seven :
    (1+(Finset.univ.filter (fun z : k×k => z.2^2=z.1^3-1)).card=4) ∧
    Irreducible (X^3-4 : k[X]) ∧ quartic=X*(X-3)^3 ∧
    ∀ {K : Type} [Field K] [CharP K 7] [DecidableEq K],∀ a i : K,a^3=4 → i^2= -1 →
      a^7=2*a ∧ i^7= -i ∧ jquot (0:K)=0 ∧ (∀ x : K,x^3=4 → jquot x=3) ∧
      (∀ x y : K,(x,y)∈pts a i ↔ y^2=x^3-1 ∧ (x=0 ∨ x^3=4)) ∧
      ∀ x y : K,∀ h : (W K).toAffine.Nonsingular x y,3 • Point.some x y h=0 ↔ x=0 ∨ x^3=4 := by
  refine ⟨by decide +kernel,irreducible,modular,?_⟩; intro K _ _ _ a i ha hi
  have e : a^7=2*a := by linear_combination a*(a^3+4)*ha+2*a*characteristic (K:=K)
  have j : i^7= -i := by linear_combination i*(i^4-i^2+1)*hi
  exact ⟨e,j,by simp [jquot],jvalues,full a i ha hi,torsion⟩
end MetaMathlibExt
