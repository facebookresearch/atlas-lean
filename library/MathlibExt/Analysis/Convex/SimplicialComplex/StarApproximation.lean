/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Analysis.Convex.SimplicialComplex.OpenStar
public import Mathlib.Topology.Homotopy.Basic
public import Mathlib.Analysis.Normed.Module.FiniteDimension

/-!
# Simplicial approximation under the open-star condition

A vertex assignment determines affine maps on the faces. They agree on overlaps, so for a
finite source complex they glue to a continuous realization map. The star condition gives a
straight-line homotopy, stationary at all points where the maps agree. No subdivision is
constructed here: the vertex assignment satisfying the condition is an input.

## References

* A. Hatcher, *Algebraic Topology*, the author's online edition
  (https://pi.math.cornell.edu/~hatcher/AT/AT.pdf, PDF dated 26 October 2022), §2.C,
  proof of Theorem 2C.1, pp. 178–179. Page numbers here are those of that edition.
-/

public noncomputable section

open Set

namespace Geometry.SimplicialComplex

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  (K : SimplicialComplex ℝ E) (L : SimplicialComplex ℝ F) (g : E → F)

private theorem exists_affine_on_face {s : Finset E} (hs : s ∈ K.faces) :
    ∃ a : E →ᵃ[ℝ] F, ∀ v ∈ s, a v = g v := by
  classical
  obtain ⟨t, hst, hI, hspan⟩ := exists_subset_affineIndependent_affineSpan_eq_top (K.indep hs)
  let b : AffineBasis t ℝ E := ⟨Subtype.val, hI, by simpa using hspan⟩
  let c (j : s) := b.coord ⟨j.val, hst j.property⟩
  let a (j : s) := (LinearMap.toSpanSingleton ℝ F (g j.val)).toAffineMap.comp (c j)
  refine ⟨∑ j : s, a j, fun v hv => ?_⟩
  let i : s := ⟨v, hv⟩
  have coord (j : s) : c j v = if j = i then 1 else 0 := by
    change b.coord _ (b ⟨v, hst hv⟩) = _
    rw [b.coord_apply]
    simp [i, Subtype.ext_iff]
  rw [FunLike.coe_sum, Finset.sum_apply]
  simp only [a, AffineMap.comp_apply, LinearMap.coe_toAffineMap, LinearMap.toSpanSingleton_apply,
    coord, ite_smul, one_smul, zero_smul, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  rfl

private def faceAffine {s : Finset E} (hs : s ∈ K.faces) : E →ᵃ[ℝ] F :=
  (K.exists_affine_on_face g hs).choose

private lemma faceAffine_vertex {s : Finset E} (hs : s ∈ K.faces) (v : E) (hv : v ∈ s) :
    K.faceAffine g hs v = g v := (K.exists_affine_on_face g hs).choose_spec v hv

private def interpolate (x : K.space) : F := K.faceAffine g (K.carrierFace_mem x) x.val

private lemma interpolate_eq {s : Finset E} (hs : s ∈ K.faces) (x : K.space)
    (hx : x.val ∈ convexHull ℝ (s : Set E)) : K.interpolate g x = K.faceAffine g hs x.val := by
  have h := (K.carrierFace_subset_iff x hs).mpr hx
  exact AffineMap.eqOn_affineSpan (f := K.faceAffine g (K.carrierFace_mem x))
    (g := K.faceAffine g hs) (fun v hv => (K.faceAffine_vertex g _ v hv).trans
      (K.faceAffine_vertex g _ v (h hv)).symm)
    (convexHull_subset_affineSpan _ (K.mem_hull_carrierFace x))

private lemma interpolate_mem {s : Finset E} (hs : s ∈ K.faces) (x : K.space)
    (hx : x.val ∈ convexHull ℝ (s : Set E)) : K.interpolate g x ∈ convexHull ℝ (g '' s) := by
  let a := K.faceAffine g hs
  have he : a '' (s : Set E) = g '' s := Set.EqOn.image_eq (K.faceAffine_vertex g hs)
  rw [← he, ← a.image_convexHull, K.interpolate_eq g hs x hx]
  exact mem_image_of_mem _ hx

private lemma continuousOn_faceAffine {s : Finset E} (hs : s ∈ K.faces) :
    ContinuousOn (K.faceAffine g hs) (convexHull ℝ (s : Set E)) := by
  let V := Submodule.span ℝ (s : Set E)
  let a := (K.faceAffine g hs).comp V.subtype.toAffineMap
  have incl : convexHull ℝ (s : Set E) ⊆ V := convexHull_min Submodule.subset_span V.convex
  rw [continuousOn_iff_continuous_domRestrict]
  exact a.continuous_of_finiteDimensional.comp
    (show Continuous (fun x : convexHull ℝ (s : Set E) => (⟨x.val, incl x.2⟩ : V)) from
      continuous_subtype_val.subtype_mk _)

variable (hK : K.faces.Finite)

include hK in
private theorem continuous_interpolate : Continuous (K.interpolate g) := by
  let S (s : K.faces) : Set K.space := Subtype.val ⁻¹' convexHull ℝ (s.val : Set E)
  have : Finite K.faces := hK.to_subtype
  apply (locallyFinite_of_finite S).continuous
  · exact Set.iUnion_eq_univ_iff.mpr fun x => ⟨⟨_, K.carrierFace_mem x⟩, K.mem_hull_carrierFace x⟩
  · exact fun s => (s.val.finite_toSet.isCompact_convexHull ℝ).isClosed.preimage
      continuous_subtype_val
  · intro s
    exact ((K.continuousOn_faceAffine g s.property).comp
      continuous_subtype_val.continuousOn (fun _ hx => hx)).congr
        (fun x hx => K.interpolate_eq g s.property x hx)

variable [DecidableEq F] (hg : ∀ s ∈ K.faces, s.image g ∈ L.faces)

/-- **A vertex map preserving faces extends affinely over the realization.** Let $K$ be a
finite geometric simplicial complex in a real normed space, and $L$ a geometric complex in a
real normed space. A vertex assignment sending every face of $K$ to a face of $L$ extends to a
continuous map $|K|\to|L|$ affine on each simplex.

Source: Allen Hatcher, [*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf),
online edition, §2.C, p. 177, on extending simplicial vertex maps by barycentric coordinates;
p. 178 for its use in the proof of Theorem 2C.1. -/
def realizeVertexMap : C(K.space, L.space) where
  toFun x := ⟨K.interpolate g x, L.convexHull_subset_space (hg _ (K.carrierFace_mem x))
    (by rw [Finset.coe_image]
        exact K.interpolate_mem g (K.carrierFace_mem x) x (K.mem_hull_carrierFace x))⟩
  continuous_toFun := (K.continuous_interpolate g hK).subtype_mk _

theorem realizeVertexMap_eqOn_face {s : Finset E} (hs : s ∈ K.faces) :
    ∃ a : E →ᵃ[ℝ] F, (∀ v ∈ s, a v = g v) ∧
      ∀ x : K.space, x.val ∈ convexHull ℝ (s : Set E) →
        (K.realizeVertexMap L g hK hg x).val = a x.val :=
  ⟨_, K.faceAffine_vertex g hs, K.interpolate_eq g hs⟩

theorem realizeVertexMap_apply_of_affine {s : Finset E} (hs : s ∈ K.faces) (a : E →ᵃ[ℝ] F)
    (ha : ∀ v ∈ s, a v = g v) (x : K.space) (hx : x.val ∈ convexHull ℝ (s : Set E)) :
    (K.realizeVertexMap L g hK hg x).val = a x.val := by
  obtain ⟨b, hb, he⟩ := K.realizeVertexMap_eqOn_face L g hK hg hs
  exact (he x hx).trans (AffineMap.eqOn_affineSpan (f := b) (g := a)
    (fun v hv => (hb v hv).trans (ha v hv).symm) (convexHull_subset_affineSpan _ hx))

theorem realizeVertexMap_vertex {v : E} (hv : v ∈ K.vertices) :
    (K.realizeVertexMap L g hK hg ⟨v, K.vertices_subset_space hv⟩).val = g v := by
  obtain ⟨a, ha, hb⟩ := K.realizeVertexMap_eqOn_face L g hK hg hv
  exact (hb _ (subset_convexHull ℝ _ (Finset.mem_singleton_self v))).trans
    (ha _ (Finset.mem_singleton_self v))

variable (f : C(K.space, L.space))
  (h : ∀ v ∈ K.vertices, MapsTo f (K.openStar {v}) (L.openStar {g v}))

/-- **Open-star containment gives a straight-line homotopy to the simplicial approximation.**
Let $f:|K|\to|L|$ be continuous for the subspace topologies inherited from real normed spaces,
with $K$ finite. Suppose $f$ sends the open star of each vertex into the open star of its
assigned vertex. The affine realization $G$ is homotopic to $f$ relative to all $x$ for which
$f(x)=G(x)$.

Source: Allen Hatcher, [*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf),
online edition, §2.C, proof of Theorem 2C.1, pp. 178–179, for the open-star implication,
straight-line homotopy and stationarity at preserved vertices. The ambient subspace-topology
formulation and stationarity on the entire coincidence set are derived here. -/
def openStarHomotopy :
    let G := K.realizeVertexMap L g hK (fun _ hs => K.image_mem_faces_of_mapsTo_openStar L f g h hs)
    f.HomotopyRel G {x | f x = G x} := by
  intro G
  have common (x : K.space) : (G x).val ∈ convexHull ℝ (L.carrierFace (f x) : Set F) := by
    apply convexHull_mono (s := g '' (K.carrierFace x : Set E)) _
      (K.interpolate_mem g (K.carrierFace_mem x) x (K.mem_hull_carrierFace x))
    rintro _ ⟨v, hv, rfl⟩
    have hs := Finset.singleton_subset_iff.mpr hv
    exact Finset.singleton_subset_iff.mp ((L.mem_openStar_iff _ _).mp
      (h v (K.down_closed (K.carrierFace_mem x) hs (Finset.singleton_nonempty v))
        ((K.mem_openStar_iff _ x).mpr hs)))
  refine { toFun := fun (t,x) => ⟨AffineMap.lineMap (f x).val (G x).val t.val, ?_⟩,
           continuous_toFun := ?_, map_zero_left := ?_, map_one_left := ?_, prop' := ?_ }
  · exact L.convexHull_subset_space (L.carrierFace_mem (f x)) (by
      rw [AffineMap.lineMap_apply_module]
      exact convex_convexHull ℝ _ (L.mem_hull_carrierFace _) (common x)
        (sub_nonneg.mpr t.property.2) t.property.1 (sub_add_cancel _ _))
  · apply Continuous.subtype_mk
    simp only [AffineMap.lineMap_apply_module]
    fun_prop
  · intro x; apply Subtype.ext; exact AffineMap.lineMap_apply_zero _ _
  · intro x; apply Subtype.ext; exact AffineMap.lineMap_apply_one _ _
  · intro t x hx; apply Subtype.ext
    change AffineMap.lineMap (f x).val (G x).val t.val = (f x).val
    rw [show G x = f x from hx.symm, AffineMap.lineMap_same_apply]

theorem openStarHomotopy_apply (t : unitInterval) (x : K.space) :
    let G := K.realizeVertexMap L g hK (fun _ hs => K.image_mem_faces_of_mapsTo_openStar L f g h hs)
    (K.openStarHomotopy L g hK f h (t, x)).val =
      (1 - t.val) • (f x).val + t.val • (G x).val :=
  AffineMap.lineMap_apply_module _ _ _

end Geometry.SimplicialComplex
