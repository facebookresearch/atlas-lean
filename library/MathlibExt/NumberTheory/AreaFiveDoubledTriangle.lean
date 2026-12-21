/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.AlgebraicGeometry.EllipticCurve.Affine.Point
import Mathlib.Tactic

/-!
# Doubling an area-five point

The rational point $(-4,-6)$ on the congruent-number curve for five yields two
right triangles by applying the signed inverse triangle map before and after doubling.

## References

* William Stein, *Elementary Number Theory: Primes, Congruences, and Secrets*,
  Example 6.5.11, p. 144, <https://wstein.org/ent/ent.pdf>.
-/

namespace MathlibExt.NumberTheory

open WeierstrassCurve Affine

private abbrev E : WeierstrassCurve.Affine ℚ := ⟨0,0,0,-25,0⟩
private abbrev X : ℚ := 1681/144
private abbrev Y : ℚ := 62279/1728
private lemma hP : E.Nonsingular (-4) (-6) := by
  rw [nonsingular_iff',equation_iff']; decide +kernel
private lemma hD : E.Nonsingular X Y := by
  rw [nonsingular_iff',equation_iff']; decide +kernel
private lemma same {a b c d : ℚ} (ha : E.Nonsingular a b) (hb : E.Nonsingular c d)
    (h₁ : a = c) (h₂ : b = d) : Point.some a b ha = Point.some c d hb := by subst c; subst d; rfl
private lemma dbl : 2 • (Point.some (-4) (-6) hP : E.Point) = .some X Y hD := by
  rw [two_nsmul]
  apply (Point.add_some (by decide +kernel : ¬((-4:ℚ) = -4 ∧ -6=E.negY (-4) (-6)))).trans
  apply same <;> decide +kernel

/-- **Doubling yields a second rational right triangle of area five.**
On $y^2=x^3-25x$, the double of $P=(-4,-6)$ is $(1681/144,62279/1728)$. Sending each
of these points through the signed inverse map and taking absolute side lengths gives
two different right triangles, each with area five.

Source: William Stein, *Elementary Number Theory: Primes, Congruences, and Secrets*,
Example 6.5.11, p. 144, <https://wstein.org/ent/ent.pdf>. -/
public theorem area_five_doubled_triangle :
    let E : WeierstrassCurve.Affine ℚ := ⟨0,0,0,-25,0⟩
    let x : ℚ := 1681/144; let y : ℚ := 62279/1728
    let g (u v : ℚ) := ((25-u^2)/v, -10*u/v, (25+u^2)/v)
    let triangle (s : ℚ × ℚ × ℚ) := s.1^2 + s.2.1^2 = s.2.2^2 ∧ |s.1| * |s.2.1| / 2 = 5
    ∃ (hp : E.Nonsingular (-4) (-6)) (hd : E.Nonsingular x y),
      2 • (Point.some (-4) (-6) hp : E.Point) = .some x y hd ∧
      g (-4) (-6) = (-3/2,-20/3,-41/6) ∧ g x y = (-1519/492,-4920/1519,3344161/747348) ∧
      triangle (g (-4) (-6)) ∧ triangle (g x y) ∧ |(g (-4) (-6)).2.2| ≠ |(g x y).2.2| := by
  exact ⟨hP,hD,dbl,by decide +kernel⟩

end MathlibExt.NumberTheory
