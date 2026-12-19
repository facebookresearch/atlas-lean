/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Analysis.Convex.SimplicialComplex.StarApproximation
import Mathlib.Analysis.Convex.SimplicialComplex.AffineIndependentUnion

/-! # Affine interpolation and the homotopy on a single edge -/

open Geometry Set

noncomputable section

namespace StarApproximationTest

private abbrev ends : Finset ℝ := {0, 1}
private def abstractEdge : PreAbstractSimplicialComplex ℝ where
  faces := {s | s.Nonempty ∧ s ⊆ ends}
  isRelLowerSet_faces := fun _ hs => ⟨hs.1, fun _ ht hn => ⟨hn, ht.trans hs.2⟩⟩

private def edge : SimplicialComplex ℝ ℝ := SimplicialComplex.ofAffineIndependent abstractEdge (by
  apply (affineIndepOn_pair ℝ (0 : ℝ) 1).affineIndependent.mono
  rintro _ hx
  obtain ⟨s, hs, hv⟩ := mem_iUnion₂.mp hx
  simpa [ends] using (show s ⊆ ends from hs.2) hv)

private lemma face : ends ∈ edge.faces := ⟨by simp [ends], Finset.Subset.rfl⟩
private lemma finiteEdge : edge.faces.Finite := ends.powerset.finite_toSet.subset fun _ hs =>
  Finset.mem_powerset.mpr hs.2
private lemma hull : convexHull ℝ (ends : Set ℝ) = Icc 0 1 := by
  simp [ends, convexHull_pair]
private lemma bounds (x : edge.space) : x.val ∈ Icc (0 : ℝ) 1 := by
  rw [← hull]
  obtain ⟨s,hs,hx⟩ := SimplicialComplex.mem_space_iff.mp x.2
  exact convexHull_mono (Finset.coe_subset.mpr hs.2) hx
private def pt (r : ℝ) (hr : r ∈ Icc 0 1) : edge.space :=
  ⟨r, edge.convexHull_subset_space face (hull ▸ hr)⟩
private def squareMap : C(edge.space, edge.space) where
  toFun x := pt (x.val ^ 2) ⟨sq_nonneg _, by nlinarith [(bounds x).1, (bounds x).2]⟩
  continuous_toFun := (continuous_subtype_val.pow 2).subtype_mk _

private lemma mapsStar (v : ℝ) (_ : v ∈ edge.vertices) :
    MapsTo squareMap (edge.openStar {v}) (edge.openStar {id v}) := by
  intro x hx
  let s := edge.carrierFace (squareMap x)
  have hs : s ∈ edge.faces := edge.carrierFace_mem _
  have hsq : x.val ^ 2 ∈ convexHull ℝ (s : Set ℝ) := edge.mem_hull_carrierFace (squareMap x)
  have hx' : x.val ∈ convexHull ℝ (s : Set ℝ) := by
    by_cases h₀ : (0 : ℝ) ∈ s
    · by_cases h₁ : (1 : ℝ) ∈ s
      · have he : s = ends := Finset.Subset.antisymm hs.2 (fun y hy => by
          rcases (show y = 0 ∨ y = 1 by simpa [ends] using hy) with rfl | rfl <;> assumption)
        rw [he, hull]
        exact bounds x
      · have he : s = {0} := Finset.Subset.antisymm (fun y hy => by
          have := (show s ⊆ ends from hs.2) hy; simp [ends] at this; aesop)
          (Finset.singleton_subset_iff.mpr h₀)
        simp [he] at hsq ⊢
        nlinarith
    · have he : s = {1} := (Finset.subset_singleton_iff.mp (show s ⊆ {1} by
        intro y hy
        have := (show s ⊆ ends from hs.2) hy
        simp [ends] at this
        aesop)).resolve_left hs.1.ne_empty
      simp [he] at hsq ⊢
      rcases hsq with h | h
      · exact h
      · linarith [(bounds x).1]
  exact (edge.mem_openStar_iff _ _).mpr
    (((edge.mem_openStar_iff _ x).mp hx).trans ((edge.carrierFace_subset_iff x hs).mpr hx'))

private lemma idFaces (s : Finset ℝ) (hs : s ∈ edge.faces) : s.image id ∈ edge.faces := by simpa
private abbrev G := edge.realizeVertexMap edge id finiteEdge idFaces

private lemma idValue (x : edge.space) : (G x).val = x.val :=
  edge.realizeVertexMap_apply_of_affine edge id finiteEdge idFaces face (AffineMap.id ℝ ℝ)
    (fun _ _ => rfl) _ (hull ▸ bounds x)

-- The affine approximation to x ↦ x² that fixes the two vertices is the identity. At x=1/2
-- the homotopy genuinely moves: halfway from 1/4 to 1/2 it is at 3/8, not at an endpoint.
example :
    let x := pt (1 / 2) (by constructor <;> norm_num)
    let t : unitInterval := ⟨1 / 2, by constructor <;> norm_num⟩
    (edge.openStarHomotopy edge id finiteEdge squareMap mapsStar (t, x)).val = 3 / 8 := by
  intro x t
  rw [edge.openStarHomotopy_apply]
  change (1 - (1 / 2 : ℝ)) • ((1 / 2 : ℝ) ^ 2) + (1 / 2 : ℝ) • (G x).val = 3 / 8
  rw [idValue]
  norm_num [x, pt]

-- Relative stationarity fixes both endpoints at every time, including the endpoint 1 where
-- x² and x have nonzero value.
example (t : unitInterval) :
    let x := pt 1 (by constructor <;> norm_num)
    edge.openStarHomotopy edge id finiteEdge squareMap mapsStar (t, x) = x := by
  intro x
  have h : squareMap x = G x := Subtype.ext (by rw [idValue]; change (1 : ℝ) ^ 2 = 1; norm_num)
  exact ((edge.openStarHomotopy edge id finiteEdge squareMap mapsStar).eq_snd t h).trans
    (Subtype.ext (idValue x))

-- Collapsing both endpoints to 0 is allowed: the repeated target vertex spans a singleton.
-- The realization is constant on the entire closed edge, not just on its vertices.
example :
    let g := fun _ : ℝ => (0 : ℝ)
    ∃ hg : ∀ s ∈ edge.faces, s.image g ∈ edge.faces,
      ∀ x, (edge.realizeVertexMap edge g finiteEdge hg x).val = 0 := by
  intro g
  have zero : {0} ∈ edge.faces :=
    edge.down_closed face (by simp [ends]) (Finset.singleton_nonempty _)
  have hg (s : Finset ℝ) (hs : s ∈ edge.faces) : s.image g ∈ edge.faces := by
    simpa [g, Finset.image_const, (edge.nonempty_of_mem_faces hs)] using zero
  exact ⟨hg, fun x => edge.realizeVertexMap_apply_of_affine edge g finiteEdge hg face
    (AffineMap.const ℝ ℝ (0 : ℝ)) (fun _ _ => rfl) x (hull ▸ bounds x)⟩

end StarApproximationTest
