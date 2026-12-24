/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Analysis.Convex.SimplicialComplex.OpenStar
import Mathlib.Analysis.Convex.SimplicialComplex.AffineIndependentUnion

/-! # Vertex stars on the boundary of a triangle -/

open Geometry Set

namespace OpenStarTest

private def boundary : PreAbstractSimplicialComplex (Fin 3) where
  faces := {s | s.Nonempty ∧ s.card ≤ 2}
  isRelLowerSet_faces := fun _ h => ⟨h.1, fun _ ht hn => ⟨hn, (Finset.card_le_card ht).trans h.2⟩⟩

private noncomputable abbrev K := SimplicialComplex.onFinsupp (𝕜 := ℝ) boundary
private noncomputable abbrev v (i : Fin 3) := Finsupp.single i (1 : ℝ)

private lemma vinj : Function.Injective v := by
  intro i j e
  by_contra h
  have he := congrArg (fun a : Fin 3 →₀ ℝ => a i) e
  simp [v, h] at he

-- Every pair of the three stars meets, but all three have empty intersection: the boundary
-- complex does not acquire a filled triangle when we take the nerve of the cover.
example : (∀ i j : Fin 3, (K.openStar {v i} ∩ K.openStar {v j}).Nonempty) ∧
    K.openStar {v 0} ∩ K.openStar {v 1} ∩ K.openStar {v 2} = ∅ := by
  classical
  constructor
  · intro i j
    have hs : {v i, v j} ∈ K.faces := by
      refine ⟨{i,j}, ⟨Finset.insert_nonempty _ _, (Finset.card_insert_le _ _).trans (by simp)⟩, ?_⟩
      simp [v]
    obtain ⟨x, hx⟩ := (K.vertexStar_intersection (Finset.insert_nonempty (v i) {v j})).2.mpr hs
    have h := (K.mem_openStar_iff _ x).mp hx
    exact ⟨x, (K.mem_openStar_iff _ _).mpr (fun _ hy => h (by aesop)),
      (K.mem_openStar_iff _ _).mpr (fun _ hy => h (by aesop))⟩
  · apply Set.eq_empty_iff_forall_notMem.mpr
    rintro x ⟨⟨h₀,h₁⟩,h₂⟩
    have hi (i : Fin 3) : v i ∈ K.carrierFace x := by
      fin_cases i <;> exact Finset.singleton_subset_iff.mp
        ((K.mem_openStar_iff _ _).mp (by assumption))
    obtain ⟨s,hs,he⟩ := K.carrierFace_mem x
    have hsub : (Finset.univ : Finset (Fin 3)) ⊆ s := by
      intro i _
      have he' : s.image v = K.carrierFace x := he
      obtain ⟨j, hj, e⟩ := Finset.mem_image.mp (he'.symm ▸ hi i : v i ∈ s.image v)
      simpa [vinj e] using hj
    have := Finset.card_le_card hsub
    have hc : s.card ≤ 2 := hs.2
    simp at this
    omega

-- At a vertex the open simplex contains the vertex itself. In particular the nerve is the
-- nonempty-face complex, even though the intersection indexed by no vertices is the whole space.
example {E : Type*} [AddCommGroup E] [Module ℝ E] (L : SimplicialComplex ℝ E)
    (a : E) (ha : a ∈ L.vertices) :
    let x : L.space := ⟨a, L.vertices_subset_space ha⟩
    x ∈ L.openSimplex {a} ∧ L.openStar ∅ = Set.univ := by
  intro x
  have hc := (L.carrierFace_subset_iff x ha).mpr
    (subset_convexHull ℝ _ (Finset.mem_singleton_self a))
  have hn := L.nonempty_of_mem_faces (L.carrierFace_mem x)
  have h := (Finset.subset_singleton_iff.mp hc).resolve_left hn.ne_empty
  exact ⟨(L.mem_openSimplex_iff ha x).mpr h,
    Set.eq_univ_of_forall fun y => (L.mem_openStar_iff _ _).mpr (Finset.empty_subset _)⟩

-- An infinite geometric complex with the subspace topology need not have open vertex stars:
-- take one singleton simplex at every point of the real line, and no edges.
private noncomputable def dust : SimplicialComplex ℝ ℝ where
  faces := {s | ∃ r, s = {r}}
  isRelLowerSet_faces := by
    rintro _ ⟨r, rfl⟩
    exact ⟨Finset.singleton_nonempty _, fun _ ht hn =>
      ⟨r, (Finset.subset_singleton_iff.mp ht).resolve_left hn.ne_empty⟩⟩
  indep := by
    rintro _ ⟨r, rfl⟩
    exact affineIndependent_of_subsingleton ℝ _
  inter_subset_convexHull := by
    rintro _ _ ⟨r,rfl⟩ ⟨s,rfl⟩ x hx
    simpa only [Finset.coe_singleton, convexHull_singleton] using
      subset_convexHull ℝ ({r} ∩ {s} : Set ℝ) (by simpa using hx : x ∈ ({r} ∩ {s} : Set ℝ))

example : ¬ IsOpen (dust.openStar {0}) := by
  let v (r : ℝ) : dust.space :=
    ⟨r, dust.vertices_subset_space (show r ∈ dust.vertices from ⟨r, rfl⟩)⟩
  have hc : Continuous v := continuous_id.subtype_mk _
  have hpre : v ⁻¹' dust.openStar {0} = {0} := by
    ext r
    have h : dust.carrierFace (v r) = {r} := by
      have hsub := (dust.carrierFace_subset_iff (v r) (show {r} ∈ dust.faces from ⟨r,rfl⟩)).mpr
        (subset_convexHull ℝ _ (Finset.mem_singleton_self r))
      exact (Finset.subset_singleton_iff.mp hsub).resolve_left
        (dust.nonempty_of_mem_faces (dust.carrierFace_mem _)).ne_empty
    simp [mem_preimage, dust.mem_openStar_iff, h, eq_comm]
  exact fun ho => not_isOpen_singleton (0 : ℝ) (hpre ▸ ho.preimage hc)

end OpenStarTest
