/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.GraphTheory.PlanarQueueNumber.FaceIncidence
public import MathlibExt.GraphTheory.PlanarQueueNumber.Faces.DisjointFaces
import Mathlib.Analysis.Convex.Topology

/-! # Closed face unions and neighborhoods along their sides -/

namespace PlanarQueueNumber.Geometry.Faces

open Set Filter
open scoped Topology

/-- **Union of empty faces.** The union of the closed hulls of all positively oriented empty
triangular faces. -/
@[expose] public def faceUnion {V : Type*} (G : SimpleGraph V) (f : V → ℝ × ℝ) : Set (ℝ × ℝ) :=
  {p | ∃ a b c, EmptyTri f G a b c ∧ p ∈ convexHull ℝ {f a, f b, f c}}

/-- **Closedness of the finite face union.** The union of all closed empty faces is closed for a
finite placement. -/
public theorem isClosed_faceUnion {V : Type*} [Finite V] (G : SimpleGraph V) (f : V → ℝ × ℝ) :
    IsClosed (faceUnion G f) := by
  let I := {t : V × V × V // EmptyTri f G t.1 t.2.1 t.2.2}
  have he : faceUnion G f = ⋃ t : I, convexHull ℝ {f t.val.1, f t.val.2.1, f t.val.2.2} := by
    ext p
    simp only [mem_iUnion, faceUnion, mem_ofPred_eq]
    constructor
    · rintro ⟨a,b,c,h,hp⟩; exact ⟨⟨(a,b,c),h⟩,hp⟩
    · rintro ⟨⟨⟨a,b,c⟩,h⟩,hp⟩; exact ⟨a,b,c,h,hp⟩
  rw [he]
  apply isClosed_iUnion_of_finite
  intro t
  exact ((finite_singleton _).insert _ |>.insert _).isClosed_convexHull ℝ

private theorem det_blend (u v a b : ℝ × ℝ) {s t : ℝ} (hst : s + t = 1) :
    orient u v (s • a + t • b) = s * orient u v a + t * orient u v b := by
  have hs : s = 1 - t := by linarith
  simp only [hs, orient, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
  ring

-- A closed oriented half-plane is convex.
public theorem convex_nonneg_orient (u v : ℝ × ℝ) : Convex ℝ {p | 0 ≤ orient u v p} := by
  intro a ha b hb s t hs ht hst
  change 0 ≤ orient u v (s • a + t • b)
  rw [det_blend _ _ _ _ hst]
  exact add_nonneg (mul_nonneg hs ha) (mul_nonneg ht hb)

private theorem affine_side_signs {a b c p : ℝ × ℝ} (ho : 0 < orient a b c)
    (hp : p ∈ segment ℝ a b) (ha : p ≠ a) (hb : p ≠ b) : 0 < orient b c p ∧ 0 < orient c a p := by
  obtain ⟨s,t,hs,ht,hst,rfl⟩ := hp
  have hs' : 0 < s := by
    apply lt_of_le_of_ne hs
    rintro rfl
    apply hb
    simp_all
  have ht' : 0 < t := by
    apply lt_of_le_of_ne ht
    rintro rfl
    apply ha
    simp_all
  have hz₁ : orient b c b = 0 := by simp [orient]
  have hz₂ : orient c a a = 0 := by unfold orient; ring
  have hc₁ : 0 < orient b c a := by rwa [Geometry.orient_cyclic]
  have hc₂ : 0 < orient c a b := by rwa [Geometry.orient_cyclic, Geometry.orient_cyclic a]
  rw [det_blend _ _ _ _ hst, det_blend _ _ _ _ hst, hz₁, hz₂, mul_zero, add_zero, mul_zero,
    zero_add]
  exact ⟨mul_pos hs' hc₁, mul_pos ht' hc₂⟩

private theorem edge_sign_iff (a b c p : ℝ × ℝ) (ho : 0 < orient a b c) :
    (p ∈ convexHull ℝ {a,b,c} ↔ 0 ≤ orient a b p ∧ 0 ≤ orient b c p ∧ 0 ≤ orient c a p) ∧
    (p ∈ interior (convexHull ℝ {a,b,c}) ↔ 0 < orient a b p ∧ 0 < orient b c p ∧
      0 < orient c a p) := by
  have he (x y z : ℝ × ℝ) : cross (y-x) (z-x) = orient x y z := by
    unfold cross orient
    simp only [Prod.fst_sub, Prod.snd_sub]
    ring
  have hc := triangle_mem_iff_edge_signs a b c p ((he a b c).symm ▸ ho)
  simpa only [he] using hc

/-- **Local coverage at a side.** At a nonendpoint of a side, the closed triangle contains a whole
neighborhood on the inward side of its supporting line (including the line itself). -/
public theorem eventually_mem_face_side {a b c p : ℝ × ℝ} (ho : 0 < orient a b c)
    (hp : p ∈ segment ℝ a b) (ha : p ≠ a) (hb : p ≠ b) :
    ∀ᶠ q in 𝓝 p, 0 ≤ orient a b q → q ∈ convexHull ℝ {a,b,c} := by
  have pos (x y : ℝ × ℝ) (h : 0 < orient x y p) : ∀ᶠ q in 𝓝 p, 0 < orient x y q := by
    have hc : Continuous (orient x y) := by unfold orient; fun_prop
    exact hc.continuousAt (Ioi_mem_nhds h)
  obtain ⟨h₁,h₂⟩ := affine_side_signs ho hp ha hb
  filter_upwards [pos b c h₁, pos c a h₂] with q hq hq' hab
  exact (edge_sign_iff _ _ _ _ ho).1.mpr ⟨hab,hq.le,hq'.le⟩

/-- **Interior or side.** A point of a nondegenerate closed triangle lies in its interior or on
one of its three sides. -/
public theorem interior_or_side {a b c p : ℝ × ℝ} (ho : cross (b - a) (c - a) ≠ 0)
    (hp : p ∈ convexHull ℝ {a,b,c}) : p ∈ interior (convexHull ℝ {a,b,c}) ∨
    p ∈ segment ℝ a b ∨ p ∈ segment ℝ b c ∨ p ∈ segment ℝ c a := by
  by_cases hi : p ∈ interior (convexHull ℝ {a,b,c})
  · exact Or.inl hi
  right
  obtain ⟨h₁,h₂,h₃⟩ := (mem_triangle_iff_bary ho).1.mp hp
  obtain h₁ | h₁ := eq_or_lt_of_le h₁
  · exact Or.inr (Or.inl ((mem_edge_of_bary_zero ho hp).1 h₁.symm))
  obtain h₂ | h₂ := eq_or_lt_of_le h₂
  · rw [segment_symm ℝ c a]; exact Or.inr (Or.inr ((mem_edge_of_bary_zero ho hp).2.1 h₂.symm))
  obtain h₃ | h₃ := eq_or_lt_of_le h₃
  · exact Or.inl ((mem_edge_of_bary_zero ho hp).2.2 h₃.symm)
  exact (hi ((mem_triangle_iff_bary ho).2.mpr ⟨h₁,h₂,h₃⟩)).elim

end PlanarQueueNumber.Geometry.Faces
