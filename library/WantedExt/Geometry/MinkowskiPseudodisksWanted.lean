/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import CSLibExt.Algorithms.Lean.Geometry.Pseudodisks
public import Mathlib.Analysis.Convex.Hull
public import Mathlib.Algebra.Group.Pointwise.Set.Basic

/-!
# Minkowski sums of convex polygons with disjoint interiors are pseudodisks

Adding one convex polygon to each of finitely many convex polygons with pairwise disjoint
interiors gives a family of pseudodisks.

## References

* [D. M. Mount, *CMSC 754: Computational Geometry* (Lecture 34, "The Union of Pseudodisks",
  Lemma 1, pp. 204–205)][mount2020cmsc754]
-/

@[expose] public section

set_option autoImplicit false

open scoped Pointwise

namespace Cslib.Algorithms.Lean.Geometry

/-- **Minkowski sums of convex polygons with disjoint interiors are pseudodisks.** In the plane
`ℝ × ℝ`, call a set a *convex polygon* when it is the convex hull of a finite set of points and
has nonempty interior; this excludes the empty set, single points and segments. Let
$T_0, \dots, T_{n-1}$ be convex polygons whose interiors are pairwise disjoint, and let $R$ be a
convex polygon. Then the Minkowski sums
$T_i \oplus R = \{t + r : t \in T_i,\ r \in R\}$ form a family of pseudodisks
(`IsPseudodiskFamily`): each is convex and, for $i \ne j$, the difference
$(T_i \oplus R) \setminus (T_j \oplus R)$ is connected, the empty set counting as connected.
The case $n = 0$ is included.

Source: [D. M. Mount, *CMSC 754: Computational Geometry* (Lecture 34, "The Union of
Pseudodisks", Lemma 1, p. 204, with its proof, pp. 204–205)][mount2020cmsc754]. Lemma 1 is
stated there for convex objects $T_i$ with disjoint interiors and a convex object $R$, and its
proof treats polygons. Taking all of them to be convex polygons, and reading a convex polygon
as the convex hull of finitely many points with nonempty interior, is this statement's
convention. -/
theorem_wanted isPseudodiskFamily_add_of_pairwise_disjoint_interior {n : ℕ}
    (T : Fin n → Set (ℝ × ℝ)) (R : Set (ℝ × ℝ))
    (hT : ∀ i, ∃ s : Finset (ℝ × ℝ), T i = convexHull ℝ (s : Set (ℝ × ℝ)))
    (hT_interior : ∀ i, (interior (T i)).Nonempty)
    (hR : ∃ s : Finset (ℝ × ℝ), R = convexHull ℝ (s : Set (ℝ × ℝ)))
    (hR_interior : (interior R).Nonempty)
    (h_disjoint : Pairwise fun i j ↦ Disjoint (interior (T i)) (interior (T j))) :
    IsPseudodiskFamily fun i ↦ T i + R

end Cslib.Algorithms.Lean.Geometry
