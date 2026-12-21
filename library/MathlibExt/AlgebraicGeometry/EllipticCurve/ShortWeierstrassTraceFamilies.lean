/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.AlgebraicGeometry.EllipticCurve.PointCount
public import Mathlib.Algebra.Field.ZMod
import Mathlib.NumberTheory.LegendreSymbol.QuadraticChar.Basic
import Mathlib.AlgebraicGeometry.EllipticCurve.NormalForms
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Two point-count computations for short Weierstrass families

## References

* F. Lemmermeyer, [*Elliptic Curves*, Take Home Exam 1](http://www.fen.bilkent.edu.tr/~franz/ta/th01.pdf), problems 3–5, pp. 1–2.
-/

namespace MetaMathlibExt
open WeierstrassCurve.Affine
private abbrev model {F : Type*} [Field F] (a b : F) : WeierstrassCurve.Affine F := ⟨0,0,0,a,b⟩
private abbrev disc {F : Type*} [Field F] (a b : F) := -4*a^3-27*b^2
private lemma equation {F : Type*} [Field F] (a b x y : F) :
    (model a b).Equation x y ↔ y^2=x^3+a*x+b := by simp [equation_iff,model]
private lemma elliptic {F : Type*} [Field F] {a b : F} (hd : disc a b ≠ 0) (h₂ : (2 : F) ≠ 0) :
    (model a b).IsElliptic := by
  let : (model a b).IsShortNF := ⟨rfl,rfl,rfl⟩
  apply (WeierstrassCurve.isElliptic_iff _).2; rw [isUnit_iff_ne_zero]
  rw [WeierstrassCurve.Δ_of_isShortNF]; change -16*(4*a^3+27*b^2) ≠ 0
  rw [show -16*(4*a^3+27*b^2)=(2:F)^4*disc a b by dsimp [disc]; ring]
  exact mul_ne_zero (pow_ne_zero _ h₂) hd
private abbrev sols {F : Type*} [Field F] (a b : F) := {xy : F × F // xy.2^2=xy.1^3+a*xy.1+b}
private def affEquiv {F : Type*} [Field F] (a b : F) :
    {xy : F × F // (model a b).Equation xy.1 xy.2} ≃ sols a b :=
  Equiv.subtypeEquivRight fun xy ↦ equation a b xy.1 xy.2
private lemma trace_sum {p : ℕ} [Fact p.Prime] (a b : ZMod p) [h : (model a b).IsElliptic]
    (hc : ringChar (ZMod p) ≠ 2) : (model a b).frobeniusTrace =
      -∑ x : ZMod p, quadraticChar (ZMod p) (x^3+a*x+b) := by
  classical
  let e : sols a b ≃ Σ x : ZMod p, {y : ZMod p // y^2=x^3+a*x+b} :=
    { toFun := fun z ↦ ⟨z.val.1,z.val.2,z.property⟩
      invFun := fun z ↦ ⟨(z.1,z.2.val),z.2.property⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }
  rw [frobeniusTrace_eq,natCard_point_eq_natCard_affineSolutions_add_one,
    Nat.card_congr ((affEquiv a b).trans e),Nat.card_sigma,Nat.card_zmod]
  push_cast
  have H (x : ZMod p) : (Nat.card {y : ZMod p // y^2=x^3+a*x+b} : ℤ) =
      quadraticChar (ZMod p) (x^3+a*x+b)+1 := by
    simpa only [Nat.card_eq_fintype_card,Fintype.card_subtype,Set.toFinset_ofPred] using
      quadraticChar_card_sqrts hc (x^3+a*x+b)
  simp_rw [H]; rw [Finset.sum_add_distrib]; simp [ZMod.card]

/-- **Trace cancellation in every nonzero discriminant fiber.**
Let $p>3$ be a prime congruent to $3$ modulo four, and fix $D\ne0$ in $\mathbb F_p$. For
$E_{a,b}:y^2=x^3+ax+b$, sum its Frobenius trace over all ordered coefficient pairs $(a,b)$
with polynomial discriminant $-4a^3-27b^2=D$. This unweighted sum is zero; it counts models,
not isomorphism classes.

Source: posed as an exercise in F. Lemmermeyer, [*Elliptic Curves*, Take Home Exam 1](http://www.fen.bilkent.edu.tr/~franz/ta/th01.pdf), nos. 3–4, pp. 1–2.
Cancellation for every nonzero $D$ is derived here. -/
public theorem short_weierstrass_fixed_discriminant_trace_cancellation {p : ℕ} [Fact p.Prime]
    (hp : 3 < p) (hmod : p % 4 = 3) (D : ZMod p) (hD : D ≠ 0) :
    let S := {q : ZMod p × ZMod p // -4*q.1^3-27*q.2^2=D}
    ∑ q : S, frobeniusTrace (⟨0,0,0,q.val.1,q.val.2⟩ : WeierstrassCurve.Affine (ZMod p)) = 0 := by
  classical
  let S := {q : ZMod p × ZMod p // disc q.1 q.2=D}
  let t (q : S) := (model q.val.1 q.val.2).frobeniusTrace
  let e : S ≃ S :=
    { toFun := fun q ↦ ⟨(q.val.1,-q.val.2),by simpa [disc] using q.property⟩
      invFun := fun q ↦ ⟨(q.val.1,-q.val.2),by simpa [disc] using q.property⟩
      left_inv := by rintro ⟨⟨a,b⟩,h⟩; simp
      right_inv := by rintro ⟨⟨a,b⟩,h⟩; simp }
  have hc : ringChar (ZMod p) ≠ 2 := by rw [ZMod.ringChar_zmod_n]; omega
  have hneg : quadraticChar (ZMod p) (-1) = -1 := by
    apply quadraticChar_neg_one_iff_not_isSquare.mpr
    rw [FiniteField.isSquare_neg_one_iff,ZMod.card]
    exact not_not.mpr hmod
  have ht (q : S) : t (e q) = -t q := by
    obtain ⟨⟨a,b⟩,hab⟩ := q
    have hn : disc a b ≠ 0 := hab ▸ hD
    let : (model a b).IsElliptic := elliptic hn (Ring.two_ne_zero hc)
    let : (model a (-b)).IsElliptic := elliptic (by simpa [disc] using hn) (Ring.two_ne_zero hc)
    change (model a (-b)).frobeniusTrace = -(model a b).frobeniusTrace
    rw [trace_sum a (-b) hc,trace_sum a b hc,neg_neg]
    have HE := Equiv.sum_comp (Equiv.neg (ZMod p))
      (fun x ↦ quadraticChar (ZMod p) (x^3+a*x+ -b))
    rw [← HE,← Finset.sum_neg_distrib]; apply Finset.sum_congr rfl; intro x _
    change -quadraticChar (ZMod p) ((-x)^3+a*(-x)+ -b)=_
    rw [show (-x)^3+a*(-x)+ -b=(-1)*(x^3+a*x+b) by ring,map_mul,hneg]; ring
  change ∑ q : S, t q = 0
  have HH := e.sum_comp t; simp_rw [ht] at HH; rw [Finset.sum_neg_distrib] at HH; omega

local instance swtfInst1 : Fact (Nat.Prime 5) := ⟨by decide⟩
private abbrev F := ZMod 5
private def good : Finset (F × F) := Finset.univ.filter fun q ↦ disc q.1 q.2 ≠ 0
private def computed (q : F × F) : ℕ :=
  (Finset.univ.filter fun t : F × F ↦ t.2^2=t.1^3+q.1*t.1+q.2).card+1
private lemma computed_eq {q : F × F} (hq : q ∈ good) :
    Nat.card (model q.1 q.2).Point = computed q := by
  let : (model q.1 q.2).IsElliptic := elliptic (Finset.mem_filter.mp hq).2 (by decide)
  rw [natCard_point_eq_natCard_affineSolutions_add_one,Nat.card_congr (affEquiv q.1 q.2)]
  change Nat.card {t : F × F // t.2^2=t.1^3+q.1*t.1+q.2}+1 = _
  rw [Nat.card_eq_fintype_card,Fintype.card_subtype]; rfl
private def flip (a b : F) : sols a b ≃ sols a (-b) where
  toFun := by
    rintro ⟨⟨x,y⟩,h⟩; refine ⟨(-x,2*y),?_⟩
    exact (show ∀ a b x y : F, y^2=x^3+a*x+b → (2*y)^2=(-x)^3+a*(-x)+ -b by decide +kernel)
      a b x y h
  invFun := by
    rintro ⟨⟨x,y⟩,h⟩; refine ⟨(-x,-2*y),?_⟩
    exact (show ∀ a b x y : F, y^2=x^3+a*x+ -b → (-2*y)^2=(-x)^3+a*(-x)+b by decide +kernel)
      a b x y h
  left_inv := by
    rintro ⟨⟨x,y⟩,h⟩; apply Subtype.ext
    exact (show ∀ x y : F, (- -x,-2*(2*y))=(x,y) by decide +kernel) x y
  right_inv := by
    rintro ⟨⟨x,y⟩,h⟩; apply Subtype.ext
    exact (show ∀ x y : F, (- -x,2*(-2*y))=(x,y) by decide +kernel) x y

/-- **Point-count spectrum of the short Weierstrass models over the field of five elements.**
For the nonsingular coefficient pairs $(a,b)$ in $\mathbb F_5^2$, let $N(a,b)$ count the
points of $y^2=x^3+ax+b$, including infinity. The twenty pairs attain all counts from two
to ten; their respective frequencies are $1,2,3,2,4,2,3,2,1$. Changing $b$ to $-b$ gives a
bijection of point sets: on affine coordinates it is $(x,y)\mapsto(-x,2y)$.

Source: posed as an exercise in F. Lemmermeyer, [*Elliptic Curves*, Take Home Exam 1](http://www.fen.bilkent.edu.tr/~franz/ta/th01.pdf), problem 5(a,b), p. 2.
The frequency table by coefficient pair and the coordinate map are derived here. -/
public theorem short_weierstrass_point_spectrum_five :
    let S := Finset.univ.filter fun q : ZMod 5 × ZMod 5 ↦ -4*q.1^3-27*q.2^2≠0
    let E (a b : ZMod 5) : WeierstrassCurve.Affine (ZMod 5) := ⟨0,0,0,a,b⟩
    let N (q : ZMod 5 × ZMod 5) := Nat.card (E q.1 q.2).Point
    S.card=20 ∧ S.image N=Finset.Icc 2 10 ∧
      ((List.range' 2 9).map fun n ↦ (S.filter fun q ↦ N q=n).card)=[1,2,3,2,4,2,3,2,1] ∧
      ∀ q ∈ S, Nonempty ((E q.1 q.2).Point ≃ (E q.1 (-q.2)).Point) := by
  let N (q : F × F) := Nat.card (model q.1 q.2).Point
  change good.card=20 ∧ good.image N=Finset.Icc 2 10 ∧
    ((List.range' 2 9).map fun n ↦ (good.filter fun q ↦ N q=n).card)=_ ∧ _
  have hS : good.image N=good.image computed := Finset.image_congr fun q h ↦ computed_eq h
  have hf (n : ℕ) : (good.filter fun q ↦ N q=n)=(good.filter fun q ↦ computed q=n) :=
    Finset.filter_congr fun q h ↦ by rw [show N q=computed q from computed_eq h]
  rw [hS]; simp_rw [hf]
  refine ⟨by decide +kernel,by decide +kernel,by decide +kernel,?_⟩
  rintro ⟨a,b⟩ hab; have hn : disc a b ≠ 0 := (Finset.mem_filter.mp hab).2
  let : (model a b).IsElliptic := elliptic hn (by decide)
  let : (model a (-b)).IsElliptic := elliptic (by simpa [disc] using hn) (by decide)
  let e := (affEquiv a b).trans ((flip a b).trans (affEquiv a (-b)).symm)
  exact ⟨(pointEquiv _).trans ((Equiv.optionCongr e).trans (pointEquiv _).symm)⟩

end MetaMathlibExt
