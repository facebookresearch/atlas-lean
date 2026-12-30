/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.InnerProductSpace.PiL2
import MathlibExt.Geometry.Euclidean.ComplexDescartesTheorem

/-!
# Descartes' circle theorem

This file proves the signed-curvature relation for four mutually tangent circles in the plane.
-/

@[expose] public section

namespace MetaMathlibExt

open scoped BigOperators

open MathlibExt.Geometry.Euclidean.ComplexDescartesTheorem

private theorem descartes_of_signed (c : Fin 4 → EuclideanSpace ℝ (Fin 2))
    (s k : Fin 4 → ℝ) (hs : ∀ i, s i ≠ 0) (hk : ∀ i, k i = 1 / s i)
    (hdist : ∀ i j, i ≠ j → dist (c i) (c j) ^ 2 = (s i + s j) ^ 2) :
    (∑ i : Fin 4, k i) ^ 2 = 2 * ∑ i : Fin 4, k i ^ 2 := by
  let f := Complex.orthonormalBasisOneI.repr.symm
  refine (complex_descartes_of_signed (fun i ↦ f (c i)) s k hs hk ?_).2
  simpa only [f.isometry.dist_eq] using hdist

/-- **Descartes' circle theorem.** Let four circles in the Euclidean plane have centers $c_i$ and
radii $r_i > 0$ for $i = 1, 2, 3, 4$, let $d$ be the Euclidean distance, and let
$k_1, k_2, k_3, k_4$ be real numbers. Suppose that either
(a) any two of the circles are externally tangent, $d(c_i, c_j) = r_i + r_j$ for $i \ne j$, and
$k_i = 1/r_i$ for every $i$; or
(b) for some index $e$, each other circle is internally tangent to circle $e$, that is,
$d(c_e, c_j) = r_e - r_j$ for $j \ne e$; any two circles other than circle $e$ are externally
tangent, $d(c_i, c_j) = r_i + r_j$ for distinct $i, j \ne e$; and $k_e = -1/r_e$ and
$k_j = 1/r_j$ for $j \ne e$.
Then $(k_1 + k_2 + k_3 + k_4)^2 = 2(k_1^2 + k_2^2 + k_3^2 + k_4^2)$.

Proof: Following the Cayley-Menger/Gram-determinant argument in Lagarias, Mallows, and Wilks,
*Beyond the Descartes circle theorem*, Section 3, and Wikipedia's proof sketch, introduce signed
radii, expand the planar Gram determinant in coordinates, and clear denominators.

Proves `Wanted` entry `descartes_circle_theorem` (statement `descartes-kissing-s1`).

Source: https://en.wikipedia.org/wiki/Descartes%27_theorem.
-/
theorem descartes_circle_theorem (c : Fin 4 → EuclideanSpace ℝ (Fin 2))
    (r k : Fin 4 → ℝ) :
    (∀ i, 0 < r i) →
    (((∀ i j, i ≠ j → dist (c i) (c j) = r i + r j) ∧ ∀ i, k i = 1 / r i) ∨
      ∃ e : Fin 4, k e = -1 / r e ∧ (∀ j, j ≠ e → k j = 1 / r j) ∧
        (∀ j, j ≠ e → dist (c e) (c j) = r e - r j) ∧
        ∀ i j, i ≠ e → j ≠ e → i ≠ j → dist (c i) (c j) = r i + r j) →
    (∑ i : Fin 4, k i) ^ 2 = 2 * ∑ i : Fin 4, k i ^ 2 := by
  intro hr htan
  obtain ⟨s, hs, hk, hdist⟩ := exists_signed_radii c r k hr htan
  exact descartes_of_signed c s k hs hk hdist

end MetaMathlibExt
