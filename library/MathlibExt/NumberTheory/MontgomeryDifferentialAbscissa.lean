/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.AlgebraicGeometry.EllipticCurve.Affine.Formula
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination

/-!
# Differential addition and doubling on a Montgomery cubic

## References

* A. Sutherland, *18.783 Elliptic Curves*, Fall 2025, Lecture 10, §10.9.
-/

namespace WeierstrassCurve.Affine
variable {K : Type*} [Field K] [DecidableEq K]

/-- **Differential addition in Montgomery coordinates.**
Let $K$ be a field and $W$ the model $v^2=u^3+au^2+bu$ with $a,b\in K$. For two affine
solutions $P=(u,v)$, $Q=(w,z)$ with $u\ne w$, let $U_+$ and $U_-$ denote the abscissas
computed by the chord formulas for $P+Q$ and $P-Q$. Then
$U_+ U_-(u-w)^2=(uw-b)^2$. For the Montgomery equation $By^2=x^3+Ax^2+x$ with $B\ne0$,
the monic coordinates are $u=Bx$, $v=B^2y$, $a=AB$, $b=B^2$. Dividing by $B^4$ recovers
the formula in the original abscissas.

Source: A. Sutherland, [*18.783 Elliptic Curves*, Lecture 10](https://math.mit.edu/classes/18.783/2025/LectureNotes10.pdf), Fall 2025, §10.9, p. 13, (13). The arbitrary coefficient $b$ in the monic model is derived here. -/
public theorem montgomery_differential_abscissa {a b u v w z : K}
    (hP : v ^ 2 = u ^ 3 + a * u ^ 2 + b * u) (hQ : z ^ 2 = w ^ 3 + a * w ^ 2 + b * w)
    (huw : u ≠ w) :
    let W : Affine K := ⟨0, a, 0, b, 0⟩
    W.addX u w (W.slope u w v z) * W.addX u w (W.slope u w v (-z)) * (u - w) ^ 2 =
      (u * w - b) ^ 2 := by
  dsimp only; rw [addX_of_X_ne huw, addX_of_X_ne huw]
  dsimp only; field_simp [sub_ne_zero.mpr huw]; grobner

/-- **Doubling without the ordinate on a Montgomery cubic.**
Let $K$ be a field and $W$ the model $v^2=u^3+au^2+bu$ for $a,b\in K$. For an affine solution
$(u,v)$ with $v\ne-v$, the abscissa computed by the tangent formula is
$(u^2-b)^2/(4u(u^2+au+b))$. This is Mathlib's `WeierstrassCurve.Affine.addX_self_of_Y_ne`
specialised to this model.

Source: A. Sutherland, [*18.783 Elliptic Curves*, Lecture 10](https://math.mit.edu/classes/18.783/2025/LectureNotes10.pdf), Fall 2025, §10.9, pp. 12–13, (9)–(10). The monic-coordinate version is derived here from the tangent calculation. -/
public theorem montgomery_double_abscissa {a b u v : K}
    (hP : v ^ 2 = u ^ 3 + a * u ^ 2 + b * u)
    (hv : v ≠ -v) :
    let W : Affine K := ⟨0, a, 0, b, 0⟩
    W.addX u u (W.slope u u v v) = (u ^ 2 - b) ^ 2 / (4 * u * (u ^ 2 + a*u+b)) := by
  let W : Affine K := ⟨0,a,0,b,0⟩
  have he : W.Equation u v := by simpa [equation_iff,W] using hP
  have hn : v ≠ W.negY u v := by simpa [negY,W] using hv
  change W.addX .. = _
  rw [addX_self_of_Y_ne he hn]; congr 1 <;> dsimp [W,b₂,b₄,b₆,b₈] <;> ring

end WeierstrassCurve.Affine
