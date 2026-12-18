/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.Field.Rat
public import Mathlib.Algebra.Group.Even
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith

/-!
# Parametrize every rational point on a pointed norm conic

## References

* [*Rational parametrization of conics*](https://people.reed.edu/~jerry/131/conics.pdf), Proposition 1.1 and §2, pp. 1–2.
-/

namespace Rat

private theorem den_ne {D : ℚ} (hd : ¬IsSquare D) (t : ℚ) : 1 - D*t^2 ≠ 0 := by
  intro h
  have ht : t ≠ 0 := by rintro rfl; norm_num at h
  apply hd; refine ⟨1/t, ?_⟩; field_simp; linear_combination -h

private def chart (D : ℚ) (hd : ¬IsSquare D) :
    Option ℚ ≃ {s : ℚ × ℚ // s.1 ^ 2 - D * s.2 ^ 2 = 1} where
  toFun
    | none => ⟨(-1, 0), by norm_num⟩
    | some t => ⟨((1+D*t^2)/(1-D*t^2), 2*t/(1-D*t^2)), by
        dsimp; field_simp [den_ne hd t]; ring⟩
  invFun s := if s.val.1 = -1 then none else some (s.val.2/(s.val.1+1))
  left_inv
    | none => by simp
    | some t => by
      dsimp
      have hn := den_ne hd t
      have H : (1 + D*t^2)/(1 - D*t^2) ≠ -1 := by
        intro h; field_simp at h; linarith
      rw [ite_eq_right H]; congr 1
      apply (div_eq_iff (by intro e; apply H; linarith)).mpr
      rw [div_add_one hn, ← mul_div_assoc]
      congr 1
      ring
  right_inv := by
    rintro ⟨⟨x,y⟩, h⟩
    change x^2 - D*y^2 = 1 at h
    dsimp
    by_cases hx : x = -1
    · subst x; rw [ite_eq_left rfl]
      have hD : D ≠ 0 := fun e ↦ hd (e ▸ IsSquare.zero)
      have hy : y = 0 := by
        have : D*y^2 = 0 := by linarith
        exact (pow_eq_zero_iff (by decide : (2 : ℕ) ≠ 0)).mp
          ((mul_eq_zero.mp this).resolve_left hD)
      subst y; rfl
    · have hxᵤ : x + 1 ≠ 0 := by intro e; apply hx; linarith
      rw [ite_eq_right hx]; apply Subtype.ext; apply Prod.ext <;> dsimp
      · apply (div_eq_iff (den_ne hd _)).mpr
        field_simp [hxᵤ]; linear_combination -(x+1)*h
      · apply (div_eq_iff (den_ne hd _)).mpr
        field_simp [hxᵤ]; linear_combination -y*h

private def translate (D c u v : ℚ) (hc : c ≠ 0) (h : u ^ 2 - D * v ^ 2 = c) :
    {s : ℚ × ℚ // s.1^2 - D*s.2^2 = 1} ≃ {s : ℚ × ℚ // s.1^2 - D*s.2^2 = c} where
  toFun s := ⟨(u*s.val.1 + D*v*s.val.2, v*s.val.1 + u*s.val.2), by
    dsimp; linear_combination (u^2-D*v^2)*s.prop + h⟩
  invFun s := ⟨((u*s.val.1-D*v*s.val.2)/c, (u*s.val.2-v*s.val.1)/c), by
    dsimp; field_simp; linear_combination (u^2-D*v^2)*s.prop + c*h⟩
  left_inv := by
    intro s; apply Subtype.ext; apply Prod.ext <;> dsimp <;> field_simp
    · linear_combination s.val.1*h
    · linear_combination s.val.2*h
  right_inv := by
    intro s; apply Subtype.ext; apply Prod.ext <;> dsimp <;> field_simp
    · linear_combination s.val.1*h
    · linear_combination s.val.2*h

/-- **Parametrization of a pointed rational norm conic.** Suppose $D$ is nonsquare and
$u^2-Dv^2=c\ne0$. The parameter $t\in\mathbb Q$ gives the product of $u+v\sqrt D$ with
$(1+t\sqrt D)/(1-t\sqrt D)$. The extra parameter gives $(-u,-v)$. Every rational point on
$x^2-Dy^2=c$ occurs exactly once.

Source: [*Rational parametrization of conics*](https://people.reed.edu/~jerry/131/conics.pdf),
Proposition 1.1 and §2, pp. 1–2, for line projection; the norm-multiplication form and the exact
bijection are derived here. -/
public def pointedNormConicEquiv (D c u v : ℚ) (hd : ¬IsSquare D) (hc : c ≠ 0)
    (h : u ^ 2 - D * v ^ 2 = c) : Option ℚ ≃ {s : ℚ × ℚ // s.1 ^ 2 - D * s.2 ^ 2 = c} :=
  (chart D hd).trans (translate D c u v hc h)

/-- **Coordinates of the pointed norm parametrization.**
Let $D,c,u,v\in\mathbb Q$ with $D$ nonsquare and $u^2-Dv^2=c\ne0$.
For $t\in\mathbb Q$, put $A=(1+Dt^2)/(1-Dt^2)$ and $B=2t/(1-Dt^2)$.
The parameter $t$ maps to $(uA+DvB,vA+uB)$; the exceptional parameter maps to $(-u,-v)$.

Source: [*Rational parametrization of conics*](https://people.reed.edu/~jerry/131/conics.pdf),
§2, pp. 1–2, for the unit-circle coordinates. -/
public theorem pointedNormConicEquiv_apply (D c u v : ℚ) (hd : ¬IsSquare D) (hc : c ≠ 0)
    (h : u ^ 2 - D * v ^ 2 = c) (s : Option ℚ) :
    ((pointedNormConicEquiv D c u v hd hc h) s).val = match s with
      | none => (-u, -v)
      | some t =>
        let A := (1 + D * t ^ 2) / (1 - D * t ^ 2)
        let B := 2 * t / (1 - D * t ^ 2)
        (u * A + D * v * B, v * A + u * B) := by
  cases s with
  | none => change (u * (-1) + D * v * 0, v * (-1) + u * 0) = (-u, -v); simp
  | some t => rfl

end Rat
