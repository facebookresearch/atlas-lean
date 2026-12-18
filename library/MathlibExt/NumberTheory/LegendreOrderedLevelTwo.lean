/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.AlgebraicGeometry.EllipticCurve.HasseInvariant
public import Mathlib.AlgebraicGeometry.EllipticCurve.Affine.Point
public import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic

/-!
# The ordered two-torsion marking of the Legendre curve

## References

* J. S. Milne, *Modular Functions and Modular Forms*, version 1.31, Example 8.9.
-/

namespace WeierstrassCurve.Affine

private def bit {G : Type*} [AddCommGroup G] (P : G) (hp : P + P = 0) : ZMod 2 →+ G where
  toFun x := if x=0 then 0 else P
  map_zero' := by simp
  map_add' := by
    intro a b; have two : ∀ j : ZMod 2, j=0 ∨ j=1 := by decide
    rcases two a with rfl|rfl <;> rcases two b with rfl|rfl <;>
      simp [show (1:ZMod 2)+1=0 by decide,hp]

open Classical in
/-- **The ordered level-two marking on a smooth Legendre curve.**
For $t\ne0,1$ over a field of characteristic zero, the ordered points $(0,0),(1,0)$ on
$y^2=x(x-1)(x-t)$ are the images of the standard generators of $(\mathbb Z/2)^2$ under an
isomorphism onto the group of rational points killed by two. Their sum is $(t,0)$.

Source: J. S. Milne, [*Modular Functions and Modular Forms*](https://www.jmilne.org/math/CourseNotes/MF.pdf), version 1.31, Example 8.9, p. 100, gives the ordered level-two structure. The explicit group-law verification, including the sum, is derived here. -/
public theorem legendre_ordered_level_two_marking {K : Type*} [Field K] [CharZero K] (t : K)
    (h0 : t ≠ 0) (h1 : t ≠ 1) :
    let W := (legendreCurve t).toAffine
    let T := (nsmulAddMonoidHom (α := W.Point) 2).ker
    ∃ (hP : W.Nonsingular 0 0) (hQ : W.Nonsingular 1 0) (hR : W.Nonsingular t 0)
      (e : (ZMod 2 × ZMod 2) ≃+ T), (e (1,0)).val = Point.some 0 0 hP ∧
      (e (0,1)).val = Point.some 1 0 hQ ∧ (e (1,1)).val = Point.some t 0 hR := by
  classical
  intro W T
  have Δ : W.Δ ≠ 0 := by
    have E : W.Δ=16*t^2*(t-1)^2 := by
      dsimp [W,toAffine,legendreCurve,WeierstrassCurve.Δ,b₂,b₄,b₆,b₈]; ring
    rw [E]; exact mul_ne_zero (mul_ne_zero (by norm_num) (pow_ne_zero _ h0))
      (pow_ne_zero _ (sub_ne_zero.mpr h1))
  have ns (x : K) (hx : x*(x-1)*(x-t)=0) : W.Nonsingular x 0 := by
    apply (equation_iff_nonsingular_of_Δ_ne_zero Δ).mp
    rw [equation_iff]; dsimp [W,toAffine,legendreCurve]; linear_combination -hx
  have hP := ns 0 (by ring); have hQ := ns 1 (by ring); have hR := ns t (by ring)
  let P : W.Point := .some 0 0 hP; let Q : W.Point := .some 1 0 hQ; let R : W.Point := .some t 0 hR
  have dblP : P+P=0 := Point.add_self_of_Y_eq (by simp [W,legendreCurve,negY])
  have dblQ : Q+Q=0 := Point.add_self_of_Y_eq (by simp [W,legendreCurve,negY])
  have plus : P+Q=R := by
    rw [show P+Q=_ from Point.add_of_X_ne (h₁ := hP) (h₂ := hQ) zero_ne_one]
    change Point.some _ _ _ = Point.some _ _ _
    rw [Point.some.injEq]; simp [slope,addX,addY,negAddY,negY,W,legendreCurve]
  let f := (bit P dblP).coprod (bit Q dblQ)
  have double (u : ZMod 2 × ZMod 2) : f u ∈ T := by
    change 2 • f u=0; rw [←map_nsmul]
    have eq : 2 • u=0 := by rcases u with ⟨a,b⟩; fin_cases a <;> fin_cases b <;> decide
    rw [eq,map_zero]
  let g := f.codRestrict T double
  have val (a b : ZMod 2) : (g (a,b)).val =
      (if a=0 then 0 else P)+(if b=0 then 0 else Q) := rfl
  have kernel (u : ZMod 2 × ZMod 2) (hu : g u=0) : u=0 := by
    obtain ⟨a,b⟩ := u; have H := congrArg Subtype.val hu
    rw [val] at H; change _= (0:W.Point) at H
    have two : ∀ j : ZMod 2, j=0 ∨ j=1 := by decide
    rcases two a with rfl|rfl <;> rcases two b with rfl|rfl
    · rfl
    · simp [Q] at H
    · simp [P] at H
    · simp [plus,R] at H
  have inj : Function.Injective g := by
    intro a b h; apply sub_eq_zero.mp; apply kernel; rw [map_sub,h,sub_self]
  have sur : Function.Surjective g := by
    rintro ⟨p,ht⟩; change 2 • p=0 at ht; rw [two_smul] at ht
    cases p with
    | zero => exact ⟨0,map_zero _⟩
    | some x y h =>
      have hy : y=W.negY x y := by
        by_contra ne; rw [Point.add_self_of_Y_ne ne] at ht; exact Point.some_ne_zero _ ht
      change y= -y-0*x-0 at hy; have hy0 : y=0 := by linear_combination hy/2
      subst y
      have he := (equation_iff _ _).mp h.1
      dsimp [W,toAffine,legendreCurve] at he
      have eqn : x*(x-1)*(x-t)=0 := by linear_combination -he
      rcases mul_eq_zero.mp eqn with h'|h'
      · rcases mul_eq_zero.mp h' with e|e
        · subst x; exact ⟨(1,0),Subtype.ext (by rw [val]; simp; rfl)⟩
        · obtain rfl := sub_eq_zero.mp e; exact ⟨(0,1),Subtype.ext (by rw [val]; simp; rfl)⟩
      · obtain rfl := sub_eq_zero.mp h'; exact ⟨(1,1),Subtype.ext (by rw [val]; simpa using plus)⟩
  refine ⟨hP,hQ,hR,AddEquiv.ofBijective g ⟨inj,sur⟩,?_,?_,?_⟩
  · change (g (1,0)).val=P; rw [val]; simp
  · change (g (0,1)).val=Q; rw [val]; simp
  · change (g (1,1)).val=R; rw [val]; simpa using plus

end WeierstrassCurve.Affine
