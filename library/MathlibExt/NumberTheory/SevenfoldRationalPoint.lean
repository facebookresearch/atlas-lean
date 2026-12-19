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
# Two rational point calculations on a short Weierstrass curve

The chord-and-tangent addition formulas verify both a mixed sum and a sevenfold multiple
with exact rational coordinates.

## References

* William Stein, *Algebraic Number Theory, a Computational Approach*, §10.1.1, pp. 112–113,
  <https://wstein.org/books/ant/ant.pdf>.
-/

namespace MathlibExt.NumberTheory

open WeierstrassCurve Affine

private abbrev curve : WeierstrassCurve.Affine ℚ := ⟨0,0,0,-5,4⟩

private lemma same {a b c d : ℚ} (ha : curve.Nonsingular a b) (hb : curve.Nonsingular c d)
    (h₁ : a = c) (h₂ : b = d) : Point.some a b ha = Point.some c d hb := by subst c; subst d; rfl

private abbrev xP : ℚ := 0
private abbrev yP : ℚ := 2
private theorem hP : curve.Nonsingular xP yP := by
  rw [nonsingular_iff',equation_iff']; decide +kernel
private abbrev ptP : curve.Point := .some xP yP hP

private abbrev xT : ℚ := 1
private abbrev yT : ℚ := 0
private theorem hT : curve.Nonsingular xT yT := by
  rw [nonsingular_iff',equation_iff']; decide +kernel
private abbrev ptT : curve.Point := .some xT yT hT

private abbrev xR : ℚ := 3
private abbrev yR : ℚ := 4
private theorem hR : curve.Nonsingular xR yR := by
  rw [nonsingular_iff',equation_iff']; decide +kernel
private abbrev ptR : curve.Point := .some xR yR hR

private abbrev xB : ℚ := 25/16
private abbrev yB : ℚ := -3/64
private theorem hB : curve.Nonsingular xB yB := by
  rw [nonsingular_iff',equation_iff']; decide +kernel
private abbrev ptB : curve.Point := .some xB yB hB

private abbrev xC : ℚ := 96/625
private abbrev yC : ℚ := -28106/15625
private theorem hC : curve.Nonsingular xC yC := by
  rw [nonsingular_iff',equation_iff']; decide +kernel
private abbrev ptC : curve.Point := .some xC yC hC

private abbrev xD : ℚ := 352225/576
private abbrev yD : ℚ := 209039023/13824
private theorem hD : curve.Nonsingular xD yD := by
  rw [nonsingular_iff',equation_iff']; decide +kernel
private abbrev ptD : curve.Point := .some xD yD hD

private abbrev xS : ℚ := 14100601873051200/48437552041038241
private abbrev yS : ℚ := -17087004418706677845235922/10660394576906522772066289
private theorem hS : curve.Nonsingular xS yS := by
  rw [nonsingular_iff',equation_iff']; decide +kernel
private abbrev ptS : curve.Point := .some xS yS hS

private theorem mix : ptP + ptT = ptR := by
  apply (Point.add_some (by decide +kernel : ¬(xP = xT ∧ yP = curve.negY xT yT))).trans
  apply same <;> decide +kernel

private theorem doubleP : ptP + ptP = ptB := by
  apply (Point.add_some (by decide +kernel : ¬(xP = xP ∧ yP = curve.negY xP yP))).trans
  apply same <;> decide +kernel

private theorem tripleP : ptB + ptP = ptC := by
  apply (Point.add_some (by decide +kernel : ¬(xB = xP ∧ yB = curve.negY xP yP))).trans
  apply same <;> decide +kernel

private theorem doubleB : ptB + ptB = ptD := by
  apply (Point.add_some (by decide +kernel : ¬(xB = xB ∧ yB = curve.negY xB yB))).trans
  apply same <;> decide +kernel

private theorem addCD : ptC + ptD = ptS := by
  apply (Point.add_some (by decide +kernel : ¬(xC = xD ∧ yC = curve.negY xD yD))).trans
  apply same <;> decide +kernel

/-- **A mixed sum and a sevenfold multiple on the curve y squared equals x cubed minus 5x plus 4.**
On $E:y^2=x^3-5x+4$ over $\mathbb Q$, put $P=(0,2)$ and $T=(1,0)$. Then $P+T=(3,4)$,
and $7P=(x_7,y_7)$ with $x_7=\tfrac{14100601873051200}{48437552041038241}$ and
$y_7=-\tfrac{17087004418706677845235922}{10660394576906522772066289}$. This does not assert that
$P$ is torsion.

Source: William Stein, *Algebraic Number Theory, a Computational Approach*, §10.1.1,
pp. 112–113, <https://wstein.org/books/ant/ant.pdf>. Stein gives the chord calculation and
prints the exact sevenfold multiple. -/
public theorem sevenfold_rational_point :
    let E : WeierstrassCurve.Affine ℚ := ⟨0,0,0,-5,4⟩
    let x : ℚ := 14100601873051200/48437552041038241
    let y : ℚ := -17087004418706677845235922/10660394576906522772066289
    ∃ (hp : E.Nonsingular 0 2) (ht : E.Nonsingular 1 0) (hr : E.Nonsingular 3 4)
      (hs : E.Nonsingular x y),
      (Point.some 0 2 hp : E.Point) + .some 1 0 ht = .some 3 4 hr ∧
        7 • (Point.some 0 2 hp : E.Point) = .some x y hs := by
  refine ⟨hP,hT,hR,hS,mix,?_⟩
  change 7 • ptP = ptS
  have two : 2 • ptP = ptB := by rw [two_nsmul,doubleP]
  have three : 3 • ptP = ptC := by rw [show 3=2+1 by decide,add_nsmul,one_nsmul,two,tripleP]
  have four : 4 • ptP = ptD := by rw [show 4=2+2 by decide,add_nsmul,two,doubleB]
  rw [show 7=3+4 by decide,add_nsmul,three,four,addCD]

end MathlibExt.NumberTheory
