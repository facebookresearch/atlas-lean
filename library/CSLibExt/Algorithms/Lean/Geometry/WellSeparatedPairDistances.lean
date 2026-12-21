/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Algorithms.Lean.Geometry.WellSeparatedPairDecomposition

/-!
# Distances within a well-separated pair

In an $s$-well separated pair $\{A, B\}$ of finite sets of points of $\mathbb{R}^d$, two points of
$A$ are at most $2/s$ times as far apart as one of them is from a point of $B$, and any two
distances between a point of $A$ and a point of $B$ agree up to the factor $1 + 4/s$.

## Main results

* `Cslib.Algorithms.Lean.Geometry.IsWellSeparatedPair.norm_sub_le_mul_norm_sub`: the two bounds.

## Implementation notes

* `Cslib.Algorithms.Lean.Geometry.IsWellSeparatedPair`, in
  `CSLibExt.Algorithms.Lean.Geometry.WellSeparatedPairDecomposition`, encloses the two sets in
  closed balls of a common radius $r$, any two points of which, one in each ball, are at distance at
  least $sr$. Two points of one ball are at distance at most $2r$, and the triangle inequality
  gives both bounds.

## References

* D. M. Mount, *CMSC 754: Computational Geometry*, lecture notes, University of Maryland,
  Spring 2020, as posted on the course's page (the version read): Lecture 16, "Well Separated
  Pairs" (p. 99), and Lecture 17, the WSPD Utility Lemma (p. 106) with its proof (pp. 106–107).
-/

public section

namespace Cslib.Algorithms.Lean.Geometry

variable {d : ℕ}

/-- **Distances within a well-separated pair.** Let $s > 0$, let $d$ be a natural number, and let
$A, B \subset \mathbb{R}^d$ be finite sets that are $s$-well separated: they are disjoint and lie
in two closed Euclidean balls of a common radius $r \ge 0$ such that any point of the first ball
and any point of the second are at distance at least $sr$. Then for all $x, x' \in A$ and
$y, y' \in B$,

$$
\|x - x'\| \le \frac{2}{s} \|x - y\| \qquad \text{and} \qquad
\|x' - y'\| \le \Big(1 + \frac{4}{s}\Big) \|x - y\|.
$$

Source: derived here, for the WSPD Utility Lemma of D. M. Mount, *CMSC 754: Computational
Geometry*, lecture notes, University of Maryland, Spring 2020, as posted on the course's page (the
version read): Lecture 17 (p. 106), which is stated there for the point sets of two nodes of a
compressed quadtree, with $s$-well separated sets as in Lecture 16 (p. 99). -/
theorem IsWellSeparatedPair.norm_sub_le_mul_norm_sub {s : ℝ}
    {A B : Finset (EuclideanSpace ℝ (Fin d))} (h : IsWellSeparatedPair s A B)
    {x x' y y' : EuclideanSpace ℝ (Fin d)} (hx : x ∈ A) (hx' : x' ∈ A) (hy : y ∈ B)
    (hy' : y' ∈ B) :
    ‖x - x'‖ ≤ 2 / s * ‖x - y‖ ∧ ‖x' - y'‖ ≤ (1 + 4 / s) * ‖x - y‖ := by
  obtain ⟨hs, -, a, b, r, -, hA, hB, hsep⟩ := h
  have hxa : dist x a ≤ r := hA hx
  have hx'a : dist x' a ≤ r := hA hx'
  have hyb : dist y b ≤ r := hB hy
  have hy'b : dist y' b ≤ r := hB hy'
  -- Two points of one ball are at distance at most `2 r`.
  have hxx' : ‖x - x'‖ ≤ 2 * r := by
    rw [← dist_eq_norm]
    linarith [dist_triangle_right x x' a]
  have hyy' : ‖y - y'‖ ≤ 2 * r := by
    rw [← dist_eq_norm]
    linarith [dist_triangle_right y y' b]
  -- Points of different balls are at distance at least `s r`.
  have hxy : s * r ≤ ‖x - y‖ := by
    rw [← dist_eq_norm]
    exact hsep x (hA hx) y (hB hy)
  have hr : 2 * r ≤ 2 / s * ‖x - y‖ := by
    rw [div_mul_eq_mul_div, le_div_iff₀ hs]
    linarith
  refine ⟨hxx'.trans hr, ?_⟩
  have htri : ‖x' - y'‖ ≤ ‖x' - x‖ + ‖x - y‖ + ‖y - y'‖ := by
    have h₁ := norm_sub_le_norm_sub_add_norm_sub x' x y'
    have h₂ := norm_sub_le_norm_sub_add_norm_sub x y y'
    linarith
  rw [norm_sub_rev x' x] at htri
  have h4 : (1 + 4 / s) * ‖x - y‖ = ‖x - y‖ + 2 * (2 / s * ‖x - y‖) := by ring
  rw [h4]
  linarith

end Cslib.Algorithms.Lean.Geometry
