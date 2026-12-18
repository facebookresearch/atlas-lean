/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.Field.Rat
import MathlibExt.NumberTheory.GeneralizedFermatExponents
import Mathlib.NumberTheory.Padics.PadicVal.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Rational cubes summing to two

## References

* K. Conrad, [*An example of descent by Euler*](https://kconrad.math.uconn.edu/blurbs/ugradnumthy/descentbyeuler.pdf),
  Corollary 2, pp. 3–4.
-/

namespace MetaMathlibExt

private lemma cube_ne_two_four (y : ℚ) : y ^ 3 ≠ 2 ∧ y ^ 3 ≠ 4 := by
  have h₂ : padicValRat 2 2 = 1 := padicValRat.self (by decide)
  have h₄ : padicValRat 2 4 = 2 := by
    rw [show (4 : ℚ) = (2 : ℚ) ^ 2 by decide, padicValRat.pow, h₂]; decide
  constructor <;> intro he <;> apply_fun padicValRat 2 at he <;>
    rw [padicValRat.pow] at he <;> first | rw [h₂] at he; omega | rw [h₄] at he; omega

/-- **Rational cubes summing to two.** For rationals $x,y$, the equation $x^3+y^3=2$ holds
if and only if $x=y=1$.

Source: K. Conrad, [*An example of descent by Euler*](https://kconrad.math.uconn.edu/blurbs/ugradnumthy/descentbyeuler.pdf),
Corollary 2, pp. 3–4. -/
public theorem rat_cube_add_cube_eq_two_iff (x y : ℚ) : x ^ 3 + y ^ 3 = 2 ↔ x = 1 ∧ y = 1 := by
  constructor
  · intro h
    have hx : x ≠ 0 := fun h₀ ↦ (cube_ne_two_four y).1 (by simpa [h₀] using h)
    have hy : y ≠ 0 := fun h₀ ↦ (cube_ne_two_four x).1 (by simpa [h₀] using h)
    let U := 2 * x / y ^ 2
    let V := 1 - 4 / y ^ 3
    have hu : U ≠ 0 := div_ne_zero (mul_ne_zero (by decide) hx) (pow_ne_zero _ hy)
    have hv : V ≠ 0 := by
      intro he; apply (cube_ne_two_four y).2
      dsimp [V] at he; field_simp at he; linarith
    have he : V ^ 2 = U ^ 3 + 1 := by
      dsimp [U, V]; field_simp; linear_combination -8 * h
    have hu₂ := eq_two_of_sq_eq_cube_add_one hu hv he
    have hv₃ : (V - 3) * (V + 3) = 0 := by rw [hu₂] at he; nlinarith only [he]
    rcases mul_eq_zero.mp hv₃ with h₃ | h₃
    · exfalso; apply (cube_ne_two_four (-y)).1
      dsimp [V] at h₃; field_simp at h₃; nlinarith only [h₃]
    · have hy₁ : y = 1 := by
        apply (Odd.pow_injective (by decide : Odd 3))
        change y ^ 3 = (1 : ℚ) ^ 3
        dsimp [V] at h₃; field_simp at h₃; linarith
      refine ⟨?_, hy₁⟩
      dsimp [U] at hu₂; rw [hy₁] at hu₂; norm_num at hu₂; linarith
  · rintro ⟨rfl, rfl⟩; norm_num

end MetaMathlibExt
