/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.AlgebraicGeometry.EllipticCurve.Affine.Point
public import Mathlib.NumberTheory.LegendreSymbol.QuadraticChar.Basic
import Mathlib.Tactic

/-!
# Rational torsion forced by a finite Montgomery model

The monic Weierstrass coordinates are $X=Bx$, $Y=B^2y$. At a half of the origin with
$X=\pm B$, the tangent passes through the origin and its third intersection is that origin.
-/

namespace MetaMathlibExt
open WeierstrassCurve WeierstrassCurve.Affine WeierstrassCurve.Affine.Point

/-- The monic model obtained from $By^2=x^3+Ax^2+x$ by scaling coordinates. -/
public def montgomeryMonic {k : Type*} [Field k] (A B : k) : WeierstrassCurve k :=
  ⟨0,A*B,0,B^2,0⟩

/-- **A finite Montgomery curve has full rational two-torsion or a half at abscissa ±1.**
Let $k$ be a finite field of characteristic not $2$ and $E:By^2=x^3+Ax^2+x$ with $B\ne0$ and
$A^2\ne4$. If $A^2-4$ is a square, $E$ has three distinct rational points of order $2$. Otherwise
$(0,0)$ is its only point of order $2$, and $E$ has a rational point of order $4$ with $x=\pm1$
whose double is $(0,0)$.

Source: Andrew V. Sutherland, MIT 18.783 *Elliptic Curves*, Spring 2019, Lecture 11,
Theorem 11.14, p. 15, <https://math.mit.edu/classes/18.783/2019/LectureNotes11.pdf#page=15>.
This is the case of finite fields. -/
public theorem finite_montgomery_curve_has_full_two_torsion_or_a_rational_half
    {k : Type*} [Field k] [Finite k] [DecidableEq k] (A B : k)
    (two : (2 : k) ≠ 0) (b0 : B ≠ 0) (disc : A ^ 2 ≠ 4) :
    let W := (montgomeryMonic A B).toAffine
    ∃ ho : W.Nonsingular 0 0, let O := Point.some 0 0 ho
      (IsSquare (A^2-4) → ∃ P Q : W.Point, P≠0 ∧ Q≠0 ∧ P≠O ∧ Q≠O ∧ P≠Q ∧
        ∀ V : W.Point, V≠0 ∧ 2 • V=0 ↔ V=O ∨ V=P ∨ V=Q) ∧
      (¬IsSquare (A^2-4) → (∀ V : W.Point, V≠0 ∧ 2 • V=0 ↔ V=O) ∧
        ∃ (X Y : k) (h : W.Nonsingular X Y), (X=B ∨ X= -B) ∧
          2 • Point.some X Y h=O ∧ addOrderOf (Point.some X Y h)=4) := by
  classical
  let montgomeryFintype := Fintype.ofFinite k
  let W := (montgomeryMonic A B).toAffine
  have a1 : W.a₁=0 := rfl; have a2 : W.a₂=A*B := rfl; have a3 : W.a₃=0 := rfl
  have a4 : W.a₄=B^2 := rfl; have a6 : W.a₆=0 := rfl
  have ho : W.Nonsingular 0 0 := by simpa [nonsingular_zero,a6,a3,a4] using b0
  refine ⟨ho,?_⟩
  let O : W.Point := .some 0 0 ho
  have on : O≠0 := some_ne_zero _
  have kill {x y : k} (h : W.Nonsingular x y) : 2 • Point.some x y h=0 ↔ y=0 := by
    rw [two_nsmul,add_eq_zero_iff_eq_neg,neg_some]
    simp only [negY,Point.some.injEq,true_and,a1,a3,zero_mul,sub_zero]
    constructor
    · intro e; apply (mul_eq_zero.mp (show 2*y=0 by linear_combination e)).resolve_left two
    · rintro rfl; simp
  have eqn {x y : k} (h : W.Nonsingular x y) : y^2=x*(x^2+A*B*x+B^2) := by
    have hh := (equation_iff ..).mp h.1; simp only [a1,a2,a3,a4,a6,zero_mul,add_zero] at hh
    linear_combination hh
  have sm {x : k} (root : x^2+A*B*x+B^2=0) : W.Nonsingular x 0 := by
    have xn : x≠0 := by rintro rfl; simp_all
    rw [nonsingular_iff',equation_iff']; simp only [a1,a2,a3,a4,a6,zero_pow (by decide : 2≠0),
      mul_zero,zero_mul,add_zero,zero_sub,neg_ne_zero,ne_eq,not_true_eq_false,or_false]
    refine ⟨by linear_combination -x*root,?_⟩
    intro e
    have dbl : x*(2*x+A*B)=0 := by linear_combination e-root
    have z := (mul_eq_zero.mp dbl).resolve_left xn
    apply disc; apply mul_right_cancel₀ (pow_ne_zero 2 b0)
    linear_combination -(A*B+2*x)*(-z) - 4*root
  have origin : 2 • O=0 := (kill ho).mpr rfl
  constructor
  · rintro ⟨s,hs⟩
    let u := B*(-A+s)/2; let v := B*(-A-s)/2
    have ru : u^2+A*B*u+B^2=0 := by dsimp [u]; field_simp; linear_combination -B^2*hs
    have rv : v^2+A*B*v+B^2=0 := by dsimp [v]; field_simp; linear_combination -B^2*hs
    have un : u≠0 := by rintro z; simp_all
    have vn : v≠0 := by rintro z; simp_all
    have uv : u≠v := by
      intro e; dsimp [u,v] at e; have bs := (div_left_inj₀ two).mp e
      have s0 : s=0 := (mul_eq_zero.mp
        (show 2*s=0 by linear_combination mul_left_cancel₀ b0 bs)).resolve_left two
      exact disc (by rw [s0] at hs; linear_combination hs)
    refine ⟨.some u 0 (sm ru),.some v 0 (sm rv),some_ne_zero _,some_ne_zero _,?_,?_,?_,?_⟩
    · simpa [O] using un
    · simpa [O] using vn
    · simpa using uv
    · intro V; constructor
      · rintro ⟨hn,hh⟩; rcases V with _|⟨x,y,h⟩
        · exact (hn rfl).elim
        · obtain rfl := (kill h).mp hh
          have H := eqn h; rcases mul_eq_zero.mp (by simpa using H.symm :
            x*(x^2+A*B*x+B^2)=0) with h0|hx
          · left; subst x; rfl
          · have fac : (x-u)*(x-v)=0 := by
              dsimp [u,v]; field_simp; linear_combination 4*hx+B^2*hs
            rcases mul_eq_zero.mp fac with e|e <;> have := sub_eq_zero.mp e <;> subst x <;> simp
      · rintro (rfl|rfl|rfl) <;> exact ⟨some_ne_zero _,(kill _).mpr rfl⟩
  · intro ns
    have plus : A+2≠0 := by intro h; apply disc; linear_combination (A-2)*h
    have minus : A-2≠0 := by intro h; apply disc; linear_combination (A+2)*h
    have ex : IsSquare ((A+2)/B) ∨ IsSquare ((A-2)/B) := by
      by_contra! h; have h₁ := quadraticChar_neg_one_iff_not_isSquare.mpr h.1
      have h₂ := quadraticChar_neg_one_iff_not_isSquare.mpr h.2
      have H : quadraticChar k (A^2-4)=1 := by
        rw [show A^2-4=(A+2)/B*((A-2)/B)*B^2 by field_simp; ring,map_mul,map_mul,h₁,h₂,
          quadraticChar_sq_one' b0]; norm_num
      exact ns ((quadraticChar_one_iff_isSquare (sub_ne_zero.mpr disc)).mp H)
    refine ⟨?_,?_⟩
    · intro V; constructor
      · rintro ⟨hn,hh⟩; rcases V with _|⟨x,y,h⟩
        · exact (hn rfl).elim
        · obtain rfl := (kill h).mp hh; have H := eqn h
          rcases mul_eq_zero.mp (by simpa using H.symm :
            x*(x^2+A*B*x+B^2)=0) with hx|hx
          · subst x; rfl
          · exfalso; apply ns; refine ⟨(2*x+A*B)/B,?_⟩; field_simp; linear_combination -4*hx
      · rintro rfl; exact ⟨on,origin⟩
    · obtain ⟨X,Y,xv,xn,yn,eqy⟩ : ∃ X Y : k, (X=B ∨ X= -B) ∧ X≠0 ∧ Y≠0 ∧
          Y^2=X^3+A*B*X^2+B^2*X := by
        rcases ex with ⟨s,hs⟩|⟨s,hs⟩
        · refine ⟨B,B^2*s,Or.inl rfl,b0,mul_ne_zero (pow_ne_zero 2 b0) ?_,?_⟩
          · rintro rfl; simp_all
          · field_simp at hs; linear_combination -B^3*hs
        · refine ⟨-B,B^2*s,Or.inr rfl,neg_ne_zero.mpr b0,mul_ne_zero (pow_ne_zero 2 b0) ?_,?_⟩
          · rintro rfl; simp_all
          · field_simp at hs; linear_combination -B^3*hs
      have h : W.Nonsingular X Y := by
        rw [nonsingular_iff',equation_iff]; simp [a1,a2,a3,a4,a6,two,yn,eqy]
      have X2 : X^2=B^2 := by rcases xv with e|e <;> simp [e]
      have neg : Y≠W.negY X Y := by
        simp only [negY,a1,a3,zero_mul,sub_zero]; intro e
        exact (mul_ne_zero two yn) (by linear_combination e)
      have sl : W.slope X X Y Y=Y/X := by
        rw [slope_of_Y_ne rfl neg]; simp only [negY,a1,a2,a3,a4,zero_mul,sub_zero]
        rw [sub_neg_eq_add,←two_mul,div_eq_div_iff (mul_ne_zero two yn) xn]
        linear_combination -2*eqy+X*X2
      have xx : W.addX X X (Y/X)=0 := by
        simp only [addX,a1,a2,zero_mul,add_zero]; field_simp; linear_combination eqy-X*X2
      have yy : W.addY X X Y (Y/X)=0 := by
        simp only [addY,negAddY,negY,xx,a1,a3,zero_mul,sub_zero]; field_simp; ring
      have dbl : 2 • Point.some X Y h=O := by
        rw [two_nsmul,add_self_of_Y_ne neg]; simp only [O,Point.some.injEq]
        exact ⟨sl.symm ▸ xx,sl.symm ▸ yy⟩
      refine ⟨X,Y,h,xv,dbl,?_⟩
      apply addOrderOf_eq_prime_pow (p := 2) (n := 1)
      · simpa using dbl.trans_ne on
      · change 4 • Point.some X Y h=0
        rw [show (4:ℕ)=2*2 by decide,mul_nsmul,dbl,origin]

end MetaMathlibExt
