/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.AlgebraicGeometry.EllipticCurve.PointCount
public import Mathlib.Algebra.Field.ZMod
import Mathlib.Tactic.FinCases

/-! # The four rational points of a characteristic-two reduction -/

namespace MetaMathlibExt
open WeierstrassCurve.Affine

/-- **The model of discriminant 23625 reduces to a cyclic group of order four over two.**
For $y^2+xy=x^3-18x+27$, the discriminant is $23625=3^3 5^3 7$. Over $\mathbb F_2$ the
point $P=(1,1)$ generates the whole group: its successive multiples are $(0,1)$, $(1,0)$
and the point at infinity.

Source: F. Lemmermeyer, [*Elliptic Curves*, Lecture 7](http://www.fen.bilkent.edu.tr/~franz/ta/ta07.pdf),
worked example on p. 5. -/
public theorem weierstrass_23625_cyclic_four_mod_two :
    let E : WeierstrassCurve ℤ := ⟨1, 0, 0, -18, 27⟩
    let W : WeierstrassCurve.Affine (ZMod 2) := E.map (Int.castRingHom (ZMod 2))
    E.Δ = 23625 ∧ E.Δ = 3 ^ 3 * 5 ^ 3 * 7 ∧
      ∃ (h : W.Nonsingular 1 1) (h₂ : W.Nonsingular 0 1) (h₃ : W.Nonsingular 1 0),
        let P := Point.some 1 1 h
        2 • P = Point.some 0 1 h₂ ∧ 3 • P = Point.some 1 0 h₃ ∧ 4 • P = 0 ∧
          addOrderOf P = 4 ∧ ∀ Q : W.Point, Q = 0 ∨ Q = P ∨ Q = 2 • P ∨ Q = 3 • P := by
  dsimp only
  let W : WeierstrassCurve.Affine (ZMod 2) := ⟨1,0,0,0,1⟩
  change _ ∧ _ ∧ ∃ (_ : W.Nonsingular 1 1) (_ : W.Nonsingular 0 1)
    (_ : W.Nonsingular 1 0), _
  have h : W.Nonsingular 1 1 := by rw [nonsingular_iff,equation_iff]; decide +kernel
  have h₂ : W.Nonsingular 0 1 := by rw [nonsingular_iff,equation_iff]; decide +kernel
  have h₃ : W.Nonsingular 1 0 := by rw [nonsingular_iff,equation_iff]; decide +kernel
  let P := Point.some 1 1 h
  have two : 2 • P = Point.some 0 1 h₂ := by
    rw [two_nsmul]; change Point.some 1 1 h + _ = _
    rw [Point.add_self_of_Y_ne (by decide +kernel)]; rw [Point.some.injEq]; decide +kernel
  have three : 3 • P = Point.some 1 0 h₃ := by
    rw [show 3=2+1 by decide,add_nsmul,one_nsmul,two]
    change Point.some 0 1 h₂ + Point.some 1 1 h=_
    rw [Point.add_of_X_ne (by decide)]; rw [Point.some.injEq]; decide +kernel
  have four : 4 • P = 0 := by
    rw [show 4=3+1 by decide,add_nsmul,one_nsmul,three]; exact Point.add_of_Y_eq rfl (by decide)
  refine ⟨by decide +kernel,by decide +kernel,h,h₂,h₃,two,three,four,?_,?_⟩
  · apply addOrderOf_eq_prime_pow (n:=1) (p:=2) _ four
    rw [pow_one,two]; exact Point.some_ne_zero h₂
  · change ∀ Q : W.Point, Q = 0 ∨ Q = P ∨ Q = 2 • P ∨ Q = 3 • P
    intro Q; rw [two,three]; cases Q with
    | zero => exact Or.inl rfl
    | some x y e =>
      have eq := e.1; rw [equation_iff] at eq
      fin_cases x <;> fin_cases y <;> first | exact Or.inr (Or.inl rfl)
                                             | exact Or.inr (Or.inr (Or.inl rfl))
                                             | exact Or.inr (Or.inr (Or.inr rfl))
                                             | exact False.elim ((by decide +kernel : ¬ _) eq)

end MetaMathlibExt
