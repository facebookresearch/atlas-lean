/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Data.Rat.Defs
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination

/-!
# Projecting four-square progressions to a cubic

## References

* K. Conrad, *Arithmetic progressions of four squares*, §2.
-/

namespace Rat

/-- **Image of the four-square projection.** For rational offsets $u,v,w$, there is a rational
$d$ such that the squares of $d+u,d+v,d+w,d$ are in arithmetic progression exactly when the
elimination cubic $(v-2w)(u^2-2v^2+w^2)=(u-2v+w)(v^2-2w^2)$ holds and the offsets do not
lie on the line $(3w,2w,w)$ away from its origin.

Source: K. Conrad, [*Arithmetic progressions of four squares*](https://kconrad.math.uconn.edu/blurbs/ugradnumthy/4squarearithprog.pdf), §2, (2.3)–(2.5), p. 3. The affine formulation retains the zero offset. -/
public theorem fourSquare_projection_iff (u v w : ℚ) :
    (∃ d : ℚ, (d + u) ^ 2 + (d + w) ^ 2 = 2 * (d + v) ^ 2 ∧
      (d + v) ^ 2 + d ^ 2 = 2 * (d + w) ^ 2) ↔
      (v - 2 * w) * (u ^ 2 - 2 * v ^ 2 + w ^ 2) = (u - 2 * v + w) * (v ^ 2 - 2 * w ^ 2) ∧
      (u = 3 * w → v = 2 * w → w = 0) := by
  constructor
  · rintro ⟨d, h₁, h₂⟩
    constructor
    · linear_combination (v-2*w)*h₁ - (u-2*v+w)*h₂
    · grind
  · rintro ⟨H, he⟩
    by_cases h : v - 2*w = 0
    · by_cases h' : u - 2*v+w = 0
      · have hw : w = 0 := he (by grind) (by grind)
        exact ⟨0, by grind⟩
      · use -(u^2-2*v^2+w^2)/(2*(u-2*v+w))
        constructor <;> field_simp [h'] <;> grind
    · use -(v^2-2*w^2)/(2*(v-2*w))
      constructor <;> field_simp [h] <;> grind

/-- **Cubic coordinates of a four-square progression.** If the squares of $a,b,c,d$ are in
arithmetic progression over the rationals and the four entries are not all equal, then
$(x,y,z)=(4(a-d),-6(a-b-c+d),a+3b-3c-d)$ is nonzero and satisfies
$y^2z=x^3-x^2z-4xz^2+4z^3$.

Source: K. Conrad, [*Arithmetic progressions of four squares*](https://kconrad.math.uconn.edu/blurbs/ugradnumthy/4squarearithprog.pdf), §2, Theorem 2.3 and (2.10), p. 6. Only the forward coordinates off the projection center are asserted here. -/
public theorem fourSquare_weierstrass_projection {a b c d : ℚ}
    (h₁ : a ^ 2 + c ^ 2 = 2 * b ^ 2) (h₂ : b ^ 2 + d ^ 2 = 2 * c ^ 2)
    (h : ¬ (a = d ∧ b = d ∧ c = d)) :
    let x := 4 * (a - d)
    let y := -6 * (a - b - c + d)
    let z := a + 3 * b - 3 * c - d
    (x ≠ 0 ∨ y ≠ 0 ∨ z ≠ 0) ∧ y ^ 2 * z = x ^ 3 - x ^ 2 * z - 4 * x * z ^ 2 + 4 * z ^ 3 := by
  dsimp only; constructor <;> grind

end Rat
