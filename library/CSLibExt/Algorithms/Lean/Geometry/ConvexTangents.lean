/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Algorithms.Lean.Geometry.SegmentIntersection
public import Cslib.Algorithms.Lean.Query.FreeM
public import Mathlib.Analysis.Convex.Hull

/-!
# Tangents from a point to a convex polygon

The input is an array of distinct extreme vertices in cyclic order, in either orientation.
A tangent is represented by an index of a vertex on its supporting line; when the tangent
contains an entire polygon side, either endpoint of that side is valid.

A search is a CSLib `FreeM` program over orientation queries. The program sees the sign
of an orientation test, not the coordinates. `FreeM.countQueries` counts the tests on the
executed branch.

## References

* D. M. Mount, *CMSC 754: Computational Geometry*, University of Maryland, Spring 2020,
  Lecture 3, p. 17 (supporting lines from an external point).
* T. M. Chan, *Optimal output-sensitive convex hull algorithms in two and three dimensions*,
  Discrete & Computational Geometry 16 (1996), 361–368, §2,
  <https://doi.org/10.1007/BF02712873>.
-/

@[expose] public section

set_option autoImplicit false

namespace Cslib.Algorithms.Lean.Geometry

universe u

/-- An array of plane points with `n` vertices, indexed by `Fin n`. -/
abbrev TangentPolygon (𝕜 : Type u) (n : Nat) := Vector (𝕜 × 𝕜) n

variable {𝕜 : Type u} [Field 𝕜] [LinearOrder 𝕜] {n : Nat}

/-- The array lists the extreme vertices of a nondegenerate convex polygon in cyclic order.
There are at least three distinct vertices. Every other vertex is strictly on the same side
of every directed boundary edge, allowing either clockwise or counterclockwise order. -/
def TangentPolygon.IsCyclicConvex (a : TangentPolygon 𝕜 n) : Prop :=
  let next (i : Fin n) : Fin n := ⟨(i.val + 1) % n, Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt)⟩
  3 ≤ n ∧ Function.Injective (fun i : Fin n ↦ a[i]) ∧
    ((∀ i j : Fin n, j ≠ i → j ≠ next i → direction a[i] a[next i] a[j] < 0) ∨
     (∀ i j : Fin n, j ≠ i → j ≠ next i → 0 < direction a[i] a[next i] a[j]))

/-- The query is outside the convex hull of the polygon's vertices. -/
def TangentPolygon.IsExterior (a : TangentPolygon 𝕜 n) (p : 𝕜 × 𝕜) : Prop :=
  p ∉ _root_.convexHull 𝕜 (Set.range fun i : Fin n ↦ a[i])

/-- The line from the query to the indexed vertex supports the polygon on its left. -/
def TangentPolygon.SupportsLeft (a : TangentPolygon 𝕜 n) (p : 𝕜 × 𝕜) (i : Fin n) : Prop :=
  p ≠ a[i] ∧ ∀ j : Fin n, direction p a[i] a[j] ≤ 0

/-- The line from the query to the indexed vertex supports the polygon on its right. -/
def TangentPolygon.SupportsRight (a : TangentPolygon 𝕜 n) (p : 𝕜 × 𝕜) (i : Fin n) : Prop :=
  p ≠ a[i] ∧ ∀ j : Fin n, 0 ≤ direction p a[i] a[j]

/-- The two indices give distinct supporting lines through the query, one for each side. -/
def TangentPolygon.IsAnswer (a : TangentPolygon 𝕜 n) (p : 𝕜 × 𝕜) (i j : Fin n) : Prop :=
  a.SupportsLeft p i ∧ a.SupportsRight p j ∧ direction p a[i] a[j] ≠ 0

/-- An operand of an orientation test: the query point or one indexed vertex. -/
inductive TangentTestPoint (n : Nat)
  | query
  | vertex (i : Fin n)

/-- One orientation test on three operands, with negative, zero and positive answers. -/
inductive TangentQuery (n : Nat) : Type → Type
  | orient (a b c : TangentTestPoint n) : TangentQuery n Ordering

/-- Answer an orientation query on the original vertices and the external point. A negative
`direction` is returned as `.lt`, zero as `.eq`, and a positive direction as `.gt`. -/
def tangentOracle (a : TangentPolygon 𝕜 n) (p : 𝕜 × 𝕜) : {ι : Type} → TangentQuery n ι → ι
  | _, .orient i j k =>
      let point : TangentTestPoint n → 𝕜 × 𝕜 := fun
        | .query => p
        | .vertex v => a[v]
      compare (direction (point i) (point j) (point k)) 0

omit [LinearOrder 𝕜] in
private theorem direction_convexCombination (p v x y : 𝕜 × 𝕜) (a b : 𝕜) (h : a + b = 1) :
    direction p v (a • x + b • y) = a * direction p v x + b * direction p v y := by
  have hp : a • p + b • p = p := by rw [← add_smul, h, one_smul]
  have hshift : a • x + b • y - p = a • (x - p) + b • (y - p) := by
    rw [smul_sub, smul_sub, sub_add_sub_comm, hp]
  simp only [direction, hshift]
  rcases x - p with ⟨x₀, x₁⟩
  rcases y - p with ⟨y₀, y₁⟩
  rcases v - p with ⟨v₀, v₁⟩
  change (a * x₀ + b * y₀) * v₁ - v₀ * (a * x₁ + b * y₁) =
    a * (x₀ * v₁ - v₀ * x₁) + b * (y₀ * v₁ - v₀ * y₁)
  ring

variable [IsStrictOrderedRing 𝕜]

private theorem convex_direction_side (p v : 𝕜 × 𝕜) (s : 𝕜) :
    Convex 𝕜 {z | s * direction p v z ≤ 0} := by
  rw [convex_iff_add_mem]
  intro x hx y hy a b ha hb hab
  change s * direction p v (a • x + b • y) ≤ 0
  rw [direction_convexCombination p v x y a b hab]
  calc
    s * (a * direction p v x + b * direction p v y) =
        a * (s * direction p v x) + b * (s * direction p v y) := by ring
    _ ≤ 0 := add_nonpos (mul_nonpos_of_nonneg_of_nonpos ha hx)
      (mul_nonpos_of_nonneg_of_nonpos hb hy)

private theorem tangentSide_range_iff_hull (a : TangentPolygon 𝕜 n) (p v : 𝕜 × 𝕜) (s : 𝕜) :
    (∀ i : Fin n, s * direction p v a[i] ≤ 0) ↔
      ∀ z ∈ _root_.convexHull 𝕜 (Set.range fun i : Fin n ↦ a[i]), s * direction p v z ≤ 0 := by
  constructor
  · intro h
    have hs : (Set.range fun i : Fin n ↦ a[i]) ⊆ {z | s * direction p v z ≤ 0} := by
      rintro _ ⟨i, rfl⟩
      exact h i
    exact fun z hz ↦ convexHull_min hs (convex_direction_side p v s) hz
  · intro h i
    exact h a[i] (subset_convexHull 𝕜 _ ⟨i, rfl⟩)

/-- The left support test on vertices holds exactly when the hull lies in the closed left
half-plane. -/
theorem TangentPolygon.supportsLeft_iff_hull (a : TangentPolygon 𝕜 n) (p : 𝕜 × 𝕜) (i : Fin n) :
    a.SupportsLeft p i ↔ p ≠ a[i] ∧
      ∀ z ∈ _root_.convexHull 𝕜 (Set.range fun j : Fin n ↦ a[j]), direction p a[i] z ≤ 0 := by
  have h := tangentSide_range_iff_hull a p a[i] 1
  simp only [one_mul] at h
  unfold SupportsLeft
  rw [h]

/-- The right support test on vertices holds exactly when the hull lies in the closed right
half-plane. -/
theorem TangentPolygon.supportsRight_iff_hull (a : TangentPolygon 𝕜 n) (p : 𝕜 × 𝕜) (i : Fin n) :
    a.SupportsRight p i ↔ p ≠ a[i] ∧
      ∀ z ∈ _root_.convexHull 𝕜 (Set.range fun j : Fin n ↦ a[j]), 0 ≤ direction p a[i] z := by
  have h := tangentSide_range_iff_hull a p a[i] (-1)
  simp only [neg_mul, one_mul, neg_nonpos] at h
  unfold SupportsRight
  rw [h]

omit [IsStrictOrderedRing 𝕜] in
/-- No vertex of the polygon equals an exterior query. -/
theorem TangentPolygon.IsExterior.ne_vertex {a : TangentPolygon 𝕜 n} {p : 𝕜 × 𝕜}
    (h : a.IsExterior p) (i : Fin n) : p ≠ a[i] := by
  intro he
  exact h (subset_convexHull 𝕜 _ ⟨i, he.symm⟩)

end Cslib.Algorithms.Lean.Geometry
