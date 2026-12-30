/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
Portions adapted from the following files in this repository:
`library/CSLibExt/Complexity/NPComplete/FlipDistancePointSetTriangulation/Internal/Geometry.lean`
Copyright (c) Meta Platforms, Inc. and affiliates. Licensed under the repository LICENSE.
-/

module

public import MathlibExt.GraphTheory.PlanarQueueNumber.Faces.HalfPlanes

/-! # Barycentric coordinates for triangles in the real plane -/

@[expose] public section

namespace PlanarQueueNumber.Geometry.Faces

open Set

/-- **First barycentric coordinate.** The oriented-area ratio giving the first barycentric
coordinate. -/
public noncomputable def bary1 (a b c x : ℝ × ℝ) : ℝ :=
  cross (c - b) (x - b) / cross (b - a) (c - a)

/-- **Second barycentric coordinate.** The oriented-area ratio giving the second barycentric
coordinate. -/
public noncomputable def bary2 (a b c x : ℝ × ℝ) : ℝ :=
  cross (a - c) (x - c) / cross (b - a) (c - a)

/-- **Third barycentric coordinate.** The oriented-area ratio giving the third barycentric
coordinate. -/
public noncomputable def bary3 (a b c x : ℝ × ℝ) : ℝ :=
  cross (b - a) (x - a) / cross (b - a) (c - a)

/-- **Partition of unity.** The three barycentric coordinates in a nondegenerate triangle sum to
one. -/
public theorem bary_sum {a b c : ℝ × ℝ} (h : cross (b - a) (c - a) ≠ 0) (x : ℝ × ℝ) :
    bary1 a b c x + bary2 a b c x + bary3 a b c x = 1 := by
  dsimp only [bary1, bary2, bary3]
  rw [← add_div, ← add_div, div_eq_iff h, one_mul]
  simp only [cross, Prod.fst_sub, Prod.snd_sub]; ring

/-- **Reconstruction from barycentric coordinates.** In a nondegenerate triangle the vertex
combination with barycentric weights reconstructs its argument. -/
public theorem bary_comb {a b c : ℝ × ℝ} (h : cross (b - a) (c - a) ≠ 0) (x : ℝ × ℝ) :
    bary1 a b c x • a + bary2 a b c x • b + bary3 a b c x • c = x := by
  apply Prod.ext <;>
    simp only [bary1, bary2, bary3, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd,
      smul_eq_mul] <;>
    field_simp [h] <;>
    simp only [cross, Prod.fst_sub, Prod.snd_sub] <;> ring

/-- **Uniqueness of barycentric coordinates.** Affine weights summing to one in a nondegenerate
triangle are its barycentric coordinates. -/
public theorem bary_unique {a b c x : ℝ × ℝ} (h : cross (b - a) (c - a) ≠ 0) {α β γ : ℝ}
    (hsum : α + β + γ = 1) (hx : α • a + β • b + γ • c = x) :
    α = bary1 a b c x ∧ β = bary2 a b c x ∧ γ = bary3 a b c x := by
  have hx1 : x.1 = α * a.1 + β * b.1 + γ * c.1 := by simpa using (congrArg Prod.fst hx).symm
  have hx2 : x.2 = α * a.2 + β * b.2 + γ * c.2 := by simpa using (congrArg Prod.snd hx).symm
  have hγ : γ = 1 - α - β := by linarith
  refine ⟨?_, ?_, ?_⟩
  · dsimp only [bary1]; rw [eq_div_iff h]
    simp only [cross, Prod.fst_sub, Prod.snd_sub, hx1, hx2, hγ]; ring
  · dsimp only [bary2]; rw [eq_div_iff h]
    simp only [cross, Prod.fst_sub, Prod.snd_sub, hx1, hx2, hγ]; ring
  · dsimp only [bary3]; rw [eq_div_iff h]
    simp only [cross, Prod.fst_sub, Prod.snd_sub, hx1, hx2, hγ]; ring

-- Barycentric coordinate 1 preserves affine combinations of two points with weights summing to
-- one.
public theorem bary1_affine {a b c x y : ℝ × ℝ} {r s : ℝ} (hrs : r + s = 1) :
    bary1 a b c (r • x + s • y) = r * bary1 a b c x + s * bary1 a b c y := by
  have hs : s = 1 - r := by linarith
  dsimp only [bary1]
  rw [← mul_div_assoc, ← mul_div_assoc, ← add_div]
  congr 1
  simp only [hs, cross, Prod.fst_sub, Prod.snd_sub, Prod.fst_add, Prod.snd_add, Prod.smul_fst,
    Prod.smul_snd, smul_eq_mul]; ring

-- Barycentric coordinate 2 preserves affine combinations of two points with weights summing to
-- one.
public theorem bary2_affine {a b c x y : ℝ × ℝ} {r s : ℝ} (hrs : r + s = 1) :
    bary2 a b c (r • x + s • y) = r * bary2 a b c x + s * bary2 a b c y := by
  have hs : s = 1 - r := by linarith
  dsimp only [bary2]
  rw [← mul_div_assoc, ← mul_div_assoc, ← add_div]
  congr 1
  simp only [hs, cross, Prod.fst_sub, Prod.snd_sub, Prod.fst_add, Prod.snd_add, Prod.smul_fst,
    Prod.smul_snd, smul_eq_mul]; ring

-- Barycentric coordinate 3 preserves affine combinations of two points with weights summing to
-- one.
public theorem bary3_affine {a b c x y : ℝ × ℝ} {r s : ℝ} (hrs : r + s = 1) :
    bary3 a b c (r • x + s • y) = r * bary3 a b c x + s * bary3 a b c y := by
  have hs : s = 1 - r := by linarith
  dsimp only [bary3]
  rw [← mul_div_assoc, ← mul_div_assoc, ← add_div]
  congr 1
  simp only [hs, cross, Prod.fst_sub, Prod.snd_sub, Prod.fst_add, Prod.snd_add, Prod.smul_fst,
    Prod.smul_snd, smul_eq_mul]; ring

-- The first vertex of a nondegenerate triangle has unit weight in its own barycentric coordinate
-- and zero elsewhere.
public theorem bary_left {a b c : ℝ × ℝ} (h : cross (b - a) (c - a) ≠ 0) :
    bary1 a b c a = 1 ∧ bary2 a b c a = 0 ∧ bary3 a b c a = 0 := by
  have h1 : cross (c - b) (a - b) = cross (b - a) (c - a) := by
    simp only [cross, Prod.fst_sub, Prod.snd_sub]; ring
  refine ⟨?_, ?_, ?_⟩
  · simp only [bary1, h1, div_self h]
  · have : cross (a - c) (a - c) = 0 := by simp [cross]
    simp [bary2, this]
  · simp [bary3, cross]

-- The second vertex of a nondegenerate triangle has unit weight in its own barycentric coordinate
-- and zero elsewhere.
public theorem bary_mid {a b c : ℝ × ℝ} (h : cross (b - a) (c - a) ≠ 0) :
    bary1 a b c b = 0 ∧ bary2 a b c b = 1 ∧ bary3 a b c b = 0 := by
  have h2 : cross (a - c) (b - c) = cross (b - a) (c - a) := by
    simp only [cross, Prod.fst_sub, Prod.snd_sub]; ring
  refine ⟨?_, ?_, ?_⟩
  · simp [bary1, cross]
  · simp only [bary2, h2, div_self h]
  · have : cross (b - a) (b - a) = 0 := by simp [cross]
    simp [bary3, this]

-- The third vertex of a nondegenerate triangle has unit weight in its own barycentric coordinate
-- and zero elsewhere.
public theorem bary_right {a b c : ℝ × ℝ} (h : cross (b - a) (c - a) ≠ 0) :
    bary1 a b c c = 0 ∧ bary2 a b c c = 0 ∧ bary3 a b c c = 1 := by
  refine ⟨?_, ?_, ?_⟩
  · have : cross (c - b) (c - b) = 0 := by simp [cross]
    simp [bary1, this]
  · simp [bary2, cross]
  · simp only [bary3, div_self h]

-- Closed and open triangle membership via barycentric coordinates (orientation-independent).
/-- **Barycentric tests for triangle membership.** In a nondegenerate triangle, nonnegative
barycentric coordinates characterize the closed hull; positive coordinates characterize its
interior. -/
public theorem mem_triangle_iff_bary {a b c x : ℝ × ℝ} (h : cross (b - a) (c - a) ≠ 0) :
    (x ∈ convexHull ℝ {a, b, c} ↔
      0 ≤ bary1 a b c x ∧ 0 ≤ bary2 a b c x ∧ 0 ≤ bary3 a b c x) ∧
    (x ∈ interior (convexHull ℝ {a, b, c}) ↔
      0 < bary1 a b c x ∧ 0 < bary2 a b c x ∧ 0 < bary3 a b c x) := by
  rcases lt_or_gt_of_ne h with hneg | hpos
  · have hpos' : 0 < cross (c - a) (b - a) := by
      simp only [cross, Prod.fst_sub, Prod.snd_sub] at hneg ⊢; linarith
    have hset : ({a, b, c} : Set (ℝ × ℝ)) = {a, c, b} := by
      ext y; simp [or_comm]
    rw [hset]
    have ht := triangle_mem_iff_edge_signs a c b x hpos'
    have h1 : bary1 a b c x = cross (b - c) (x - c) / cross (c - a) (b - a) := by
      dsimp only [bary1]
      rw [div_eq_div_iff h hpos'.ne']
      simp only [cross, Prod.fst_sub, Prod.snd_sub]; ring
    have h2 : bary2 a b c x = cross (c - a) (x - a) / cross (c - a) (b - a) := by
      dsimp only [bary2]
      rw [div_eq_div_iff h hpos'.ne']
      simp only [cross, Prod.fst_sub, Prod.snd_sub]; ring
    have h3 : bary3 a b c x = cross (a - b) (x - b) / cross (c - a) (b - a) := by
      dsimp only [bary3]
      rw [div_eq_div_iff h hpos'.ne']
      simp only [cross, Prod.fst_sub, Prod.snd_sub]; ring
    rw [ht.1, ht.2, h1, h2, h3,
      div_nonneg_iff, div_nonneg_iff, div_nonneg_iff,
      div_pos_iff, div_pos_iff, div_pos_iff]
    constructor <;> (constructor <;> intro hh <;>
      rcases hh with ⟨hA, hB, hC⟩)
    · exact ⟨Or.inl ⟨hB, hpos'.le⟩, Or.inl ⟨hA, hpos'.le⟩, Or.inl ⟨hC, hpos'.le⟩⟩
    · exact ⟨by rcases hB with ⟨u, _⟩ | ⟨_, u⟩ <;> linarith,
        by rcases hA with ⟨u, _⟩ | ⟨_, u⟩ <;> linarith,
        by rcases hC with ⟨u, _⟩ | ⟨_, u⟩ <;> linarith⟩
    · exact ⟨Or.inl ⟨hB, hpos'⟩, Or.inl ⟨hA, hpos'⟩, Or.inl ⟨hC, hpos'⟩⟩
    · exact ⟨by rcases hB with ⟨u, _⟩ | ⟨_, u⟩ <;> linarith,
        by rcases hA with ⟨u, _⟩ | ⟨_, u⟩ <;> linarith,
        by rcases hC with ⟨u, _⟩ | ⟨_, u⟩ <;> linarith⟩
  · have ht := triangle_mem_iff_edge_signs a b c x hpos
    rw [ht.1, ht.2]
    dsimp only [bary1, bary2, bary3]
    constructor
    · rw [div_nonneg_iff, div_nonneg_iff, div_nonneg_iff]
      constructor
      · rintro ⟨h1, h2, h3⟩
        exact ⟨Or.inl ⟨h2, hpos.le⟩, Or.inl ⟨h3, hpos.le⟩, Or.inl ⟨h1, hpos.le⟩⟩
      · rintro ⟨h1, h2, h3⟩
        exact ⟨by rcases h3 with ⟨u, _⟩ | ⟨_, u⟩ <;> linarith,
          by rcases h1 with ⟨u, _⟩ | ⟨_, u⟩ <;> linarith,
          by rcases h2 with ⟨u, _⟩ | ⟨_, u⟩ <;> linarith⟩
    · rw [div_pos_iff, div_pos_iff, div_pos_iff]
      constructor
      · rintro ⟨h1, h2, h3⟩
        exact ⟨Or.inl ⟨h2, hpos⟩, Or.inl ⟨h3, hpos⟩, Or.inl ⟨h1, hpos⟩⟩
      · rintro ⟨h1, h2, h3⟩
        exact ⟨by rcases h3 with ⟨u, _⟩ | ⟨_, u⟩ <;> linarith,
          by rcases h1 with ⟨u, _⟩ | ⟨_, u⟩ <;> linarith,
          by rcases h2 with ⟨u, _⟩ | ⟨_, u⟩ <;> linarith⟩

end PlanarQueueNumber.Geometry.Faces
