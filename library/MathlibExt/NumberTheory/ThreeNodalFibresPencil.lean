/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.AlgebraicGeometry.EllipticCurve.Affine.Basic
public import Mathlib.Analysis.Complex.Polynomial.Basic
public import Mathlib.Algebra.MvPolynomial.PDeriv
import Mathlib.Tactic

/-!
# The three nodal fibers of a factored Weierstrass pencil

## References

* J. S. Milne, *Elliptic Curves*, second edition, II, Example 7.1(c).
-/

namespace WeierstrassCurve
open MvPolynomial

private noncomputable abbrev model (t : ℂ) : WeierstrassCurve ℂ := ⟨0,0,0,-(3+t^2),2-2*t^2⟩
private noncomputable abbrev surface : MvPolynomial (Fin 3) ℂ :=
  X 1^2-(X 0-1+X 2)*(X 0-1-X 2)*(X 0+2)

/-- **The three bad fibers of the factored cubic pencil are nodal.**
For a complex parameter $t$ consider $y^2=(x-1+t)(x-1-t)(x+2)=x^3-(3+t^2)x+2-2t^2$. Its standard
Weierstrass discriminant is $64t^2(t^2-9)^2$, which vanishes exactly at $t=0,\pm3$. In the zero
fiber the node is at $(1,0)$, while in the two other bad fibers it is at $(-2,0)$. At each node the
total affine surface is singular as well. The translated quadratic term gives two distinct tangents.

Source: J. S. Milne, [*Elliptic Curves*, second edition](https://www.jmilne.org/math/Books/EC2.pdf), II, Example 7.1(c), p. 78. Milne works out the zero fiber; the full parameter list, the checks at the other two fibers and the Weierstrass discriminant normalization are derived here. -/
public theorem three_nodal_fibres_of_factored_cubic_pencil (t : ℂ) :
    let E : WeierstrassCurve ℂ := ⟨0,0,0,-(3+t^2),2-2*t^2⟩
    let F : MvPolynomial (Fin 3) ℂ := X 1^2-(X 0-1+X 2)*(X 0-1-X 2)*(X 0+2)
    E.Δ=64*t^2*(t^2-9)^2 ∧ (E.Δ=0 ↔ t=0 ∨ t=3 ∨ t= -3) ∧
      ∀ x y : ℂ, (E.toAffine.Equation x y ∧ ¬ E.toAffine.Nonsingular x y ↔
        y=0 ∧ ((t=0 ∧ x=1) ∨ ((t=3 ∨ t= -3) ∧ x= -2))) ∧
        (E.toAffine.Equation x y ∧ ¬E.toAffine.Nonsingular x y →
          (∀ i : Fin 3, eval ![x,y,t] (pderiv i F)=0) ∧
          ∃ a b : ℂ, a≠b ∧ ∀ u v : ℂ,
            v^2-(x+u-1+t)*(x+u-1-t)*(x+u+2)=(v-a*u)*(v-b*u)-u^3) := by
  intro E F
  have disc : E.Δ=64*t^2*(t^2-9)^2 := by dsimp [E,Δ,b₂,b₄,b₆,b₈]; ring
  have bad : E.Δ=0 ↔ t=0 ∨ t=3 ∨ t= -3 := by rw [disc]; constructor <;> intro h <;> grind
  refine ⟨disc,bad,?_⟩; intro x y
  have classify : E.toAffine.Equation x y ∧ ¬ E.toAffine.Nonsingular x y ↔
      y=0 ∧ ((t=0 ∧ x=1) ∨ ((t=3 ∨ t= -3) ∧ x= -2)) := by
    constructor
    · rintro ⟨he,hs⟩
      have vals := bad.mp (show E.Δ=0 by
        by_contra ne; exact hs ((E.toAffine.equation_iff_nonsingular_of_Δ_ne_zero ne).mp he))
      rw [Affine.nonsingular_iff,Affine.equation_iff] at hs
      have orig := (Affine.equation_iff ..).mp he
      simp only [E,zero_mul,add_zero,sub_zero] at orig hs
      push Not at hs
      obtain ⟨dx,dy⟩ := hs orig
      have y0 : y=0 := by linear_combination dy/2
      refine ⟨y0,?_⟩
      have pc : x^3-(3+t^2)*x+(2-2*t^2)=0 := by rw [y0] at orig; linear_combination -orig
      have dc : 3*x^2=3+t^2 := by linear_combination -dx
      rcases vals with v|v|v
      · refine Or.inl ⟨v,?_⟩; rw [v] at pc dc; linear_combination (x*dc/3-pc)/2
      · refine Or.inr ⟨Or.inl v,?_⟩; rw [v] at pc dc; linear_combination (x*dc/3-pc)/8
      · refine Or.inr ⟨Or.inr v,?_⟩; rw [v] at pc dc; linear_combination (x*dc/3-pc)/8
    · rintro ⟨rfl,conds⟩; rcases conds with ⟨rfl,rfl⟩|⟨v,rfl⟩
      · norm_num [Affine.nonsingular_iff,Affine.equation_iff,E]
      · rcases v with rfl|rfl <;> norm_num [Affine.nonsingular_iff,Affine.equation_iff,E]
  refine ⟨classify,?_⟩; intro H; obtain ⟨rfl,vals⟩ := classify.mp H
  have g (c : ℂ) (hc : c≠0) : ∃ a b : ℂ, a≠b ∧ a+b=0 ∧ a*b= -c := by
    obtain ⟨a,ha⟩ := IsAlgClosed.exists_pow_nat_eq c (by decide : 0<2)
    refine ⟨a,-a,?_,by ring,by linear_combination -ha⟩; intro e; apply hc
    have h0 : a=0 := by linear_combination e/2
    rw [←ha,h0]; norm_num
  rcases vals with ⟨v,rfl⟩|⟨v,rfl⟩
  · subst t; constructor
    · intro i; fin_cases i <;> norm_num [F,pderiv_mul,pderiv_pow,pderiv_X]
    · obtain ⟨a,b,ne,sum,prod⟩ := g 3 (by norm_num); refine ⟨a,b,ne,?_⟩; intro u v
      linear_combination v*u*sum-u^2*prod
  · rcases v with rfl|rfl <;> constructor
    all_goals first
      | intro i; fin_cases i <;> norm_num [F,pderiv_mul,pderiv_pow,pderiv_X]
      | obtain ⟨a,b,ne,sum,prod⟩ := g (-6) (by norm_num); refine ⟨a,b,ne,?_⟩; intro u v
        linear_combination v*u*sum-u^2*prod

end WeierstrassCurve
