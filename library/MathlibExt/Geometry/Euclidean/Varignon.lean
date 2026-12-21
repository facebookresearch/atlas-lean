/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Geometry.TwoD
import Mathlib.Analysis.Convex.Independent
import Mathlib.Geometry.Euclidean.Angle.Oriented.Affine
import Mathlib.Geometry.Euclidean.Sphere.Basic
import Mathlib.Order.CompletePartialOrder
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

@[expose] public section

namespace MetaMathlibExt

section
open scoped EuclideanSpace

/-- **Varignon's theorem.** Let $A$, $B$, $C$, $D$ be any four points of the Euclidean plane
$\mathbb{R}^2$, degenerate and self-crossing configurations included, and let $P$, $Q$, $R$,
$S$ be the midpoints of $AB$, $BC$, $CD$, $DA$, that is $2P = A + B$, $2Q = B + C$,
$2R = C + D$ and $2S = D + A$. Write $[XYZ]$ for the oriented area of the triangle $XYZ$,
positive when $X$, $Y$, $Z$ are listed counterclockwise. Then $P + R = Q + S$, so the diagonals
of $PQRS$ bisect each other and $PQRS$ is a possibly degenerate parallelogram, and
$$2([PQR] + [PRS]) = [ABC] + [ACD],$$
that is, the signed area of $PQRS$ is half the signed area of $ABCD$.

Proves `Wanted` entry `varignon`.

Source: https://en.wikipedia.org/wiki/Varignon%27s_theorem.
`A B C D` are arbitrary points in the Euclidean plane, including degenerate or
self-crossing configurations.
`P Q R S` are the midpoints of sides AB, BC, CD, DA (`2 • P = A + B`, etc.).
Conclusion: `P + R = Q + S` (the diagonals of PQRS bisect each other, i.e. PQRS is a
parallelogram via parallel opposite sides / bisecting diagonals), and twice the signed area of
PQRS, expressed through `EuclideanGeometry.orientedTriangleArea`, equals the signed area of ABCD.
-/
theorem varignon :
  ∀ (A B C D P Q R S : EuclideanSpace ℝ (Fin 2)),
    2 • P = A + B → 2 • Q = B + C → 2 • R = C + D → 2 • S = D + A →
    P + R = Q + S ∧
    2 * (EuclideanGeometry.orientedTriangleArea P Q R +
      EuclideanGeometry.orientedTriangleArea P R S) =
      EuclideanGeometry.orientedTriangleArea A B C +
        EuclideanGeometry.orientedTriangleArea A C D := by
  intro A B C D P Q R S hP hQ hR hS
  rw [two_nsmul, ← two_smul ℝ, ← eq_inv_smul_iff₀ (two_ne_zero : (2 : ℝ) ≠ 0)] at hP hQ hR hS
  have hPR : P + R = Q + S := by
    apply PiLp.ext
    intro i
    simp [hP, hQ, hR, hS, smul_eq_mul]
    ring
  refine ⟨hPR, ?_⟩
  simp only [EuclideanGeometry.orientedTriangleArea_eq_det]
  simp [Matrix.det_fin_three]
  simp [hP, hQ, hR, hS, smul_eq_mul]
  ring

end

end MetaMathlibExt
