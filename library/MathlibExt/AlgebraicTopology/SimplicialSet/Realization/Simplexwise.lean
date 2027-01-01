/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.AlgebraicTopology.SimplicialSet.Realization.Points

/-!
# The realization of a simplicial set, simplex by simplex

The barycentric points of a simplex of a simplicial set are the images of the points of a standard
simplex under the realized classifying map of the simplex, and openness of a subset of the
realization is checked on the simplices.
-/

@[expose] public section

universe u

open CategoryTheory Simplicial Opposite Convexity

namespace SSet.Realization

variable {K : SSet.{u}}

/-- The point with barycentric coordinates `a` in a simplex `σ` of `K` is the image, under the
realization of the map `Δ[n] ⟶ K` corresponding to `σ`, of the point of the realization of `Δ[n]`
with barycentric coordinates `a`. This is a corollary of `sSetTopAdj_unit_app_app_down`. -/
lemma point_eq_map {n : ℕ} (σ : K _⦋n⦌) (a : StdSimplex ℝ (Fin (n + 1))) :
    point σ a = toTop.map (yonedaEquiv.symm σ) (⦋n⦌.toTopHomeo.symm a) :=
  ConcreteCategory.congr_hom (sSetTopAdj_unit_app_app_down K (op ⦋n⦌) σ) (ULift.up a)

/-- A subset of the realization of a simplicial set is open if, for every simplex, the barycentric
coordinates of the points of the simplex lying in this subset form an open set. -/
lemma isOpen_of_point {U : Set (toTop.obj K)}
    (h : ∀ (n : ℕ) (σ : K _⦋n⦌), IsOpen (point σ ⁻¹' U)) : IsOpen U := by
  obtain ⟨g, hg⟩ := exists_desc (X := K) (Z := TopCat.of (ULift.{u} Prop))
    (fun {d} σ => ⟨fun a => ⟨point σ a ∈ U⟩, continuous_uliftUp.comp
      (continuous_Prop.mpr (h d.len σ))⟩)
    (fun r x w => congrArg (fun z => ULift.up (z ∈ U)) (point_map r x w))
  have hU : U = {x | (g x).down} := Set.ext fun x => by
    obtain ⟨d, σ, a, rfl⟩ := exists_point x
    exact (iff_of_eq (congrArg ULift.down (hg σ a))).symm
  rw [hU]
  exact continuous_Prop.mp (continuous_uliftDown.comp g.hom.continuous)

end SSet.Realization
