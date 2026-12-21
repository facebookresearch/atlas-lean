/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Data.Rat.Defs
public import Mathlib.Logic.Equiv.Defs
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Three squares in progression and a rational cubic

## References

* K. Conrad, *Arithmetic progressions of three squares*, Appendix A.
-/

namespace Rat

private def points (n : ℚ) := {p : ℚ × ℚ // p.2^2 = p.1^3 - n^2*p.1 ∧ p.2 ≠ 0}
private def triples (n : ℚ) := {v : ℚ × ℚ × ℚ // v.2.1^2 - v.1^2 = n ∧ v.2.2^2 - v.2.1^2 = n}

private lemma den_ne {r s t n : ℚ} (hn : n ≠ 0) (h : s ^ 2 - r ^ 2 = n) (h' : t ^ 2 - s ^ 2 = n) :
    r - 2 * s + t ≠ 0 := by grind

private def toCurve {n : ℚ} (hn : n ≠ 0) : triples n → points n
  | ⟨⟨r,s,t⟩,h,h'⟩ =>
    have hd := den_ne hn h h'
    ⟨(n*(r-t)/(r-2*s+t), 2*n^2/(r-2*s+t)), by
      constructor
      · change (2*n^2/(r-2*s+t))^2 = _
        field_simp [hd]; grind
      · exact div_ne_zero (by positivity) hd⟩

private def fromCurve {n : ℚ} : points n → triples n
  | ⟨⟨x,y⟩,h,hy⟩ =>
    ⟨((-(x^2)+2*n*x+n^2)/(2*y), (-(x^2)-n^2)/(2*y), (-(x^2)-2*n*x+n^2)/(2*y)), by
      constructor <;> dsimp only <;> field_simp [hy] <;> grind⟩

/-- **Three squares in progression and a cubic curve.** For nonzero rational $n$, signed
rational triples $(r,s,t)$ with $s^2-r^2=t^2-s^2=n$ correspond bijectively to rational
solutions of $y^2=x^3-n^2x$ with $y\ne0$.

Source: K. Conrad, [*Arithmetic progressions of three squares*](https://kconrad.math.uconn.edu/blurbs/ugradnumthy/3squarearithprog.pdf), Appendix A, Theorem A.1, pp. 7–8 (both rational maps). -/
public def threeSquareProgressionEquiv (n : ℚ) (hn : n ≠ 0) :
    {v : ℚ × ℚ × ℚ // v.2.1 ^ 2 - v.1 ^ 2 = n ∧ v.2.2 ^ 2 - v.2.1 ^ 2 = n} ≃
    {p : ℚ × ℚ // p.2 ^ 2 = p.1 ^ 3 - n ^ 2 * p.1 ∧ p.2 ≠ 0} where
  toFun := toCurve hn
  invFun := fromCurve
  left_inv := by
    rintro ⟨⟨r,s,t⟩,h,h'⟩
    have hd := den_ne hn h h'
    apply Subtype.ext; apply Prod.ext
    · dsimp only [fromCurve, toCurve]; field_simp [hn, hd]; grind
    · apply Prod.ext <;> dsimp only [fromCurve, toCurve] <;> field_simp [hn, hd] <;> grind
  right_inv := by
    rintro ⟨⟨x,y⟩,h,hy⟩
    apply Subtype.ext; apply Prod.ext <;> dsimp only [fromCurve, toCurve] <;>
      field_simp [hn, hy] <;> grind

/-- **Coordinates from a square progression.** For signed rational entries $r,s,t$ whose squares
have nonzero common difference $n$, set $D=r-2s+t$. The corresponding affine point has
coordinates $n(r-t)/D$ and $2n^2/D$.

Source: K. Conrad, [*Arithmetic progressions of three squares*](https://kconrad.math.uconn.edu/blurbs/ugradnumthy/3squarearithprog.pdf), Theorem A.1, p. 7. -/
public theorem threeSquareProgressionEquiv_apply {n r s t : ℚ} (hn : n ≠ 0)
    (h : s ^ 2 - r ^ 2 = n) (h' : t ^ 2 - s ^ 2 = n) :
    (threeSquareProgressionEquiv n hn ⟨(r, s, t), h, h'⟩).1 =
      (n * (r - t) / (r - 2 * s + t), 2 * n ^ 2 / (r - 2 * s + t)) := by
  change (toCurve hn ⟨(r, s, t), h, h'⟩).1 = _
  unfold toCurve
  split; grind

end Rat
