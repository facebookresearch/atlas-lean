/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.Field.Rat
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Weierstrass charts for two Fermat quartics

## References

* F. Lemmermeyer, [*Elliptic Curves*, Homework 1](http://www.fen.bilkent.edu.tr/~franz/ta/ehw01.pdf), problems 1–2, p. 1.
-/

namespace MetaMathlibExt
private abbrev Quart (c : ℚ) := {P : ℚ × ℚ // P.2^2=P.1^4+c}
private abbrev Cub (d : ℚ) := {P : ℚ × ℚ // P.2^2=P.1^3+d*P.1 ∧ P.1≠0}

private def chart (c d : ℚ) (hc : c ≠ 0) (hd : d = -4 * c) : Quart c ≃ Cub d where
  toFun := by
    rintro ⟨⟨x,z⟩,h⟩; change z^2=x^4+c at h
    let v := 2*(z+x^2); refine ⟨(v,2*x*v),?_,?_⟩
    · change (2*x*v)^2 = v^3+d*v; rw [hd]
      have H : v^2-4*x^2*v-4*c=0 := by dsimp [v]; linear_combination 4*h
      linear_combination -v*H
    · change v ≠ 0; intro hv; have hh : z = -x^2 := by dsimp [v] at hv; linarith
      rw [hh] at h; apply hc; linear_combination -h
  invFun := by
    rintro ⟨⟨v,u⟩,h,hv⟩; change u^2=v^3+d*v at h; rw [hd] at h; change v ≠ 0 at hv
    let x := u/(2*v); refine ⟨(x,v/2-x^2),?_⟩
    have H : x*(2*v)=u := (div_mul_cancel₀ _ (mul_ne_zero (by decide) hv))
    have hh : 4*v*x^2=v^2-4*c := by
      apply mul_left_cancel₀ hv; rw [← H] at h; linear_combination h
    change (v/2-x^2)^2=x^4+c; linear_combination -hh/4
  left_inv := by
    rintro ⟨⟨x,z⟩,h⟩; change z^2=x^4+c at h
    have hn : z+x^2 ≠ 0 := by
      intro hh; have hh' : z = -x^2 := by linarith
      rw [hh'] at h; apply hc; linear_combination -h
    apply Subtype.ext; apply Prod.ext <;> dsimp <;> field_simp
    ring
  right_inv := by
    rintro ⟨⟨v,u⟩,h,hv⟩; change v ≠ 0 at hv
    apply Subtype.ext; apply Prod.ext <;> dsimp <;> field_simp
    all_goals ring

private def shrink : Cub 16 ≃ Cub 1 where
  toFun := by
    rintro ⟨⟨v,u⟩,h,hv⟩; change u^2=v^3+16*v at h; change v ≠ 0 at hv
    exact ⟨(v/4,u/8),by dsimp; linear_combination h/64,div_ne_zero hv (by decide)⟩
  invFun := by
    rintro ⟨⟨v,u⟩,h,hv⟩; change u^2=v^3+1*v at h; change v ≠ 0 at hv
    exact ⟨(4*v,8*u),by dsimp; linear_combination 64*h,mul_ne_zero (by decide) hv⟩
  left_inv := by rintro ⟨⟨v,u⟩,h⟩; apply Subtype.ext; apply Prod.ext <;> dsimp <;> ring
  right_inv := by rintro ⟨⟨v,u⟩,h⟩; apply Subtype.ext; apply Prod.ext <;> dsimp <;> ring

/-- **Inverse Weierstrass charts for the two Fermat quartics.**
For $c=1$ and $c=-4$ consider the rational affine solutions $(x,z)$ of $z^2=x^4+c$.
They correspond, respectively, to the points $(v,u)$ with $v\ne0$ on $u^2=v^3-4v$ and
$u^2=v^3+v$. For $c=1$ the maps give $v=2(z+x^2),u=2xv$ and $x=u/(2v),z=v/2-x^2$.
For $c=-4$ they give $v=(z+x^2)/2,u=xv$ and $x=u/v,z=2v-x^2$.
The excluded affine cubic point is $(0,0)$; no points at infinity are part of these charts.

Source: posed as an exercise in F. Lemmermeyer, [*Elliptic Curves*, Homework 1](http://www.fen.bilkent.edu.tr/~franz/ta/ehw01.pdf), problems 1–2, p. 1.
The displayed charts and inverse identities are derived here. -/
public theorem fermat_quartic_weierstrass_charts :
    let Q (c : ℚ) := {P : ℚ × ℚ // P.2^2=P.1^4+c}
    let E (d : ℚ) := {P : ℚ × ℚ // P.2^2=P.1^3+d*P.1 ∧ P.1≠0}
    (∃ e : Q 1 ≃ E (-4), (∀ P, (e P).val.1 = 2*(P.val.2+P.val.1^2) ∧
      (e P).val.2 = 2*P.val.1*(e P).val.1) ∧ ∀ P, (e.symm P).val.1 = P.val.2/(2*P.val.1) ∧
      (e.symm P).val.2 = P.val.1/2-(e.symm P).val.1^2) ∧
    (∃ e : Q (-4) ≃ E 1, (∀ P, (e P).val.1 = (P.val.2+P.val.1^2)/2 ∧
      (e P).val.2 = P.val.1*(e P).val.1) ∧ ∀ P, (e.symm P).val.1 = P.val.2/P.val.1 ∧
      (e.symm P).val.2 = 2*P.val.1-(e.symm P).val.1^2) := by
  refine ⟨⟨chart 1 (-4) (by decide) (by decide +kernel),fun _ ↦ ⟨rfl,rfl⟩,fun _ ↦ ⟨rfl,rfl⟩⟩,?_⟩
  refine ⟨(chart (-4) 16 (by decide) (by decide +kernel)).trans shrink,?_,?_⟩
  · rintro ⟨⟨x,z⟩,h⟩; constructor <;> dsimp [chart,shrink] <;> ring
  · rintro ⟨⟨v,u⟩,h,hv⟩; change v ≠ 0 at hv
    constructor <;> dsimp [chart,shrink] <;> field_simp <;> ring

end MetaMathlibExt
