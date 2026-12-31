/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.InnerProductSpace.PiL2

/-!
# Descartes' circle theorem

This file proves the signed-curvature relation for four mutually tangent circles in the plane.
-/

@[expose] public section

namespace MetaMathlibExt

open scoped BigOperators

/-- Let $c_0, c_1, c_2, c_3$ be points of the Euclidean plane and let $D_{ij}$ be the squared
distance of $c_i$ and $c_j$ for $i \ne j$. Then the Gram determinant of $c_1 - c_0$, $c_2 - c_0$ and
$c_3 - c_0$ vanishes. The left side is four times this determinant, written in the $D_{ij}$. -/
private theorem planar_gram_det_eq_zero (c : Fin 4 → EuclideanSpace ℝ (Fin 2))
    (D : Fin 4 → Fin 4 → ℝ) (hD : ∀ i j, i ≠ j → dist (c i) (c j) ^ 2 = D i j) :
    4 * D 0 1 * D 0 2 * D 0 3 +
      (D 0 1 + D 0 2 - D 1 2) * (D 0 1 + D 0 3 - D 1 3) * (D 0 2 + D 0 3 - D 2 3) -
      D 0 1 * (D 0 2 + D 0 3 - D 2 3) ^ 2 - D 0 2 * (D 0 1 + D 0 3 - D 1 3) ^ 2 -
      D 0 3 * (D 0 1 + D 0 2 - D 1 2) ^ 2 = 0 := by
  simp_rw [EuclideanSpace.dist_sq_eq, Fin.sum_univ_two, Real.dist_eq, sq_abs] at hD
  rw [← hD 0 1 (by decide), ← hD 0 2 (by decide), ← hD 0 3 (by decide), ← hD 1 2 (by decide),
    ← hD 1 3 (by decide), ← hD 2 3 (by decide)]
  ring

/-- Let $c_0, c_1, c_2, c_3$ be points of the Euclidean plane, let $s_i$ be nonzero real numbers
(signed radii) and let $k_i = 1/s_i$. If the squared distance of $c_i$ and $c_j$ is $(s_i + s_j)^2$
for all $i \ne j$, then $(\sum_i k_i)^2 = 2 \sum_i k_i^2$. -/
private theorem descartes_of_signed (c : Fin 4 → EuclideanSpace ℝ (Fin 2))
    (s k : Fin 4 → ℝ) (hs : ∀ i, s i ≠ 0) (hk : ∀ i, k i = 1 / s i)
    (hdist : ∀ i j, i ≠ j → dist (c i) (c j) ^ 2 = (s i + s j) ^ 2) :
    (∑ i : Fin 4, k i) ^ 2 = 2 * ∑ i : Fin 4, k i ^ 2 := by
  have hgram := planar_gram_det_eq_zero c (fun i j ↦ (s i + s j) ^ 2) hdist
  have h0 := hs 0
  have h1 := hs 1
  have h2 := hs 2
  have h3 := hs 3
  simp only [Fin.sum_univ_four, hk]
  field_simp
  linear_combination (1 / 16) * hgram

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
  rcases htan with ⟨hdist, hk⟩ | ⟨e, hke, hk, hdist_e, hdist⟩
  · exact descartes_of_signed c r k (fun i ↦ (hr i).ne') hk fun i j hij ↦ by rw [hdist i j hij]
  -- The enclosing circle `e` gets the negative radius `-r e`.
  · refine descartes_of_signed c (Function.update r e (-r e)) k (fun i ↦ ?_) (fun i ↦ ?_)
      fun i j hij ↦ ?_
    · rcases eq_or_ne i e with rfl | hi <;> simp [*, (hr i).ne']
    · rcases eq_or_ne i e with rfl | hi <;> simp [*, neg_div]
    · rcases eq_or_ne i e with rfl | hi
      · rw [hdist_e j hij.symm, Function.update_self, Function.update_of_ne hij.symm]
        ring
      rcases eq_or_ne j e with rfl | hj
      · rw [dist_comm, hdist_e i hi, Function.update_self, Function.update_of_ne hi]
        ring
      · rw [hdist i j hi hj hij, Function.update_of_ne hi, Function.update_of_ne hj]

end MetaMathlibExt
