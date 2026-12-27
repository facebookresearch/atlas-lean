/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Basic.Real.Basic
import Mathlib.Tactic

/-!
# A smooth projective double cover with no real points

Homogenize using the extra coordinate $U$ for the square of the affine parameter. This
keeps the two geometric points above infinity separate; the singular plane closure does not.
-/

namespace MetaMathlibExt

/-- Homogeneous equations in coordinates $[X:Y:U:Z]$ for the negative quartic double cover. -/
public def negativeQuarticModel {k : Type*} [Field k] (X Y U Z : k) : Prop :=
  X ^ 2 = U * Z ∧ Y ^ 2 + U ^ 2 + Z ^ 2 = 0

private lemma regular {k : Type*} [Field k] (two : (2 : k) ≠ 0) {X Y U Z a b : k}
    (h : negativeQuarticModel X Y U Z) (nz : X ≠ 0 ∨ Y ≠ 0 ∨ U ≠ 0 ∨ Z ≠ 0)
    (hX : 2 * a * X = 0) (hY : 2 * b * Y = 0)
    (hU : -a * Z + 2 * b * U = 0) (hZ : -a * U + 2 * b * Z = 0) : a = 0 ∧ b = 0 := by
  obtain ⟨f,g⟩ := h
  by_cases bz : b=0
  · refine ⟨?_,bz⟩; by_contra az
    have zx : X=0 := (mul_eq_zero.mp hX).resolve_left (mul_ne_zero two az)
    have zu : U=0 := by simpa [bz,az] using hZ
    have zz : Z=0 := by simpa [bz,az] using hU
    have zy : Y=0 := by simpa [zu,zz] using g
    tauto
  · have zy := (mul_eq_zero.mp hY).resolve_left (mul_ne_zero two bz)
    by_cases az : a=0
    · have zu : U=0 := by simpa [az,two,bz] using hU
      have zz : Z=0 := by simpa [az,two,bz] using hZ
      have zx : X=0 := by simpa [zu] using f
      tauto
    · have zx := (mul_eq_zero.mp hX).resolve_left (mul_ne_zero two az)
      rcases mul_eq_zero.mp (show U*Z=0 by simpa [zx] using f.symm) with zu|zz
      · have zz : Z=0 := by simpa [zy,zu] using g
        tauto
      · have zu : U=0 := by simpa [zy,zz] using g
        tauto

/-- **The smooth projective model of the negative quartic has no real or rational point.**
The curve $y^2=-x^4-1$ has a smooth projective model in $\mathbb P^3$ with coordinates $[X:Y:U:Z]$,
given by the two quadrics $X^2=UZ$ and $Y^2+U^2+Z^2=0$. It has no real, hence no rational, point.
Over every field with $2 \ne 0$, its chart $Z=1$ is $U=X^2$, $Y^2=-X^4-1$, the gradients of the
two quadrics are linearly independent at every nonzero solution, and its nonzero solutions with
$Z=0$ are exactly those with $X=0$, $U\ne0$ and $(Y/U)^2=-1$.

Source: Andrew V. Sutherland, MIT 18.783 *Elliptic Curves*, Spring 2019, Lecture 1,
slide 7, <https://math.mit.edu/classes/18.783/2019/Lecture1.pdf#page=7>.
The two-quadric presentation, the absence of real points and the separate check at infinity are
derived here. -/
public theorem negative_quartic_double_cover_has_no_real_projective_point :
    (∀ X Y U Z : ℝ, negativeQuarticModel X Y U Z → X = 0 ∧ Y = 0 ∧ U = 0 ∧ Z = 0) ∧
    (∀ X Y U Z : ℚ, negativeQuarticModel X Y U Z → X = 0 ∧ Y = 0 ∧ U = 0 ∧ Z = 0) ∧
    ∀ (k : Type*) [Field k], (2 : k) ≠ 0 →
      (∀ x y u : k, negativeQuarticModel x y u 1 ↔ u = x ^ 2 ∧ y ^ 2 = -x ^ 4 - 1) ∧
      (∀ X Y U Z a b : k, negativeQuarticModel X Y U Z → (X ≠ 0 ∨ Y ≠ 0 ∨ U ≠ 0 ∨ Z ≠ 0) →
        2 * a * X = 0 → 2 * b * Y = 0 → -a * Z + 2 * b * U = 0 →
        -a * U + 2 * b * Z = 0 → a = 0 ∧ b = 0) ∧
      ∀ X Y U : k, (X ≠ 0 ∨ Y ≠ 0 ∨ U ≠ 0) → (negativeQuarticModel X Y U 0 ↔
        X = 0 ∧ U ≠ 0 ∧ (Y / U) ^ 2 = -1) := by
  have noReal (X Y U Z : ℝ) (h : negativeQuarticModel X Y U Z) : X=0 ∧ Y=0 ∧ U=0 ∧ Z=0 := by
    obtain ⟨f,g⟩ := h
    have y : Y=0 := by nlinarith [sq_nonneg U,sq_nonneg Z,sq_nonneg Y]
    have u : U=0 := by nlinarith [sq_nonneg U,sq_nonneg Z,sq_nonneg Y]
    have z : Z=0 := by nlinarith [sq_nonneg U,sq_nonneg Z,sq_nonneg Y]
    exact ⟨by simpa [u] using f,y,u,z⟩
  refine ⟨noReal,?_,?_⟩
  · intro X Y U Z h
    obtain ⟨f,g⟩ := h; exact_mod_cast noReal X Y U Z ⟨by exact_mod_cast f,by exact_mod_cast g⟩
  intro k _ two
  refine ⟨?_,fun _ _ _ _ _ _ ↦ regular two,?_⟩
  · intro x y u; simp only [negativeQuarticModel,mul_one,one_pow]; constructor
    · rintro ⟨rfl,g⟩; exact ⟨rfl,by linear_combination g⟩
    · rintro ⟨rfl,g⟩; exact ⟨rfl,by linear_combination g⟩
  · intro X Y U nz; constructor
    · rintro ⟨f,g⟩; have x : X=0 := by simpa using f
      have u : U≠0 := by
        intro e; have y : Y=0 := by simpa [e] using g
        tauto
      refine ⟨x,u,?_⟩; field_simp; linear_combination g
    · rintro ⟨rfl,u,h⟩; refine ⟨by simp,?_⟩; field_simp at h; linear_combination h

end MetaMathlibExt
