/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.AlgebraicTopology.SimplicialSet.Realization.Simplexwise
public import MathlibExt.AlgebraicTopology.SimplicialSet.RealizationProduct.Probes
public import Mathlib.Geometry.Convex.ConvexSpace.CompactSpaceStdSimplex

/-!
# The realization of a product with a simplex

The map given by the projections from the realization of the product of a simplicial set `A` with
`Δ[k]` to the product of the realization of `A` with the standard simplex of dimension `k` has a
continuous right inverse, which is natural in `A` and in `Δ[k]`.
-/

@[expose] public noncomputable section

universe u

open CategoryTheory Simplicial Opposite Convexity MonoidalCategory CartesianMonoidalCategory

namespace SSet

open Realization

/-- The barycentric coordinates in `Δ[n]` of the point with barycentric coordinates `c` in a simplex
`σ` of `Δ[n]` are the image of `c` under the map of vertices given by `σ`. -/
lemma toTopHomeo_point {n m : ℕ} (σ : (Δ[n] : SSet.{u}) _⦋m⦌) (c : StdSimplex ℝ (Fin (m + 1))) :
    ⦋n⦌.toTopHomeo (point σ c) = c.map σ := by
  let θ : ⦋m⦌ ⟶ ⦋n⦌ := stdSimplex.objEquiv σ
  have h : yonedaEquiv.symm σ = SSet.stdSimplex.map θ := by
    rw [Equiv.symm_apply_eq, yonedaEquiv_map, Equiv.symm_apply_apply]
  rw [point_eq_map, h, SimplexCategory.toTopHomeo_naturality_apply, Homeomorph.apply_symm_apply]
  rfl

namespace ProductSimplex

variable {k : ℕ}

/-- The projections from the realization of `A ⊗ Δ[k]` to the realization of `A` and to the standard
simplex of dimension `k`, as a continuous map to the product. -/
def proj (k : ℕ) (A : SSet.{u}) :
    C(toTop.obj (A ⊗ Δ[k]), toTop.obj A × StdSimplex ℝ (Fin (k + 1))) :=
  ⟨fun z => (toTop.map (fst A Δ[k]) z, ⦋k⦌.toTopHomeo (toTop.map (snd A Δ[k]) z)),
    (toTop.map _).hom.continuous.prodMk (⦋k⦌.toTopHomeo.continuous.comp
      (toTop.map _).hom.continuous)⟩

private lemma proj_point (A : SSet.{u}) {m : ℕ} (σ : (A ⊗ Δ[k]) _⦋m⦌)
    (c : StdSimplex ℝ (Fin (m + 1))) : proj k A (point σ c) = (point σ.1 c, c.map σ.2) := by
  refine Prod.ext ?_ ?_
  · exact map_point (fst A Δ[k]) σ c
  · change ⦋k⦌.toTopHomeo (toTop.map (snd A Δ[k]) (point σ c)) = _
    rw [map_point]
    exact toTopHomeo_point _ _

private lemma proj_bijective (k : ℕ) (A : SSet.{u}) : Function.Bijective (proj k A) :=
  ((Equiv.refl _).prodCongr ⦋k⦌.toTopHomeo.toEquiv).bijective.comp
    (bijective_realizationProdComparison A Δ[k])

private lemma proj_map {A B : SSet.{u}} (f : A ⟶ B) (z : toTop.obj (A ⊗ Δ[k])) :
    proj k B (toTop.map (f ▷ Δ[k]) z) = (toTop.map f (proj k A z).1, (proj k A z).2) := by
  obtain ⟨⟨m⟩, σ, c, rfl⟩ := exists_point z
  rw [map_point, proj_point, proj_point, map_point]
  rfl

private instance t2Space_stdSimplex {n : ℕ} : T2Space (StdSimplex ℝ (Fin (n + 1))) :=
  (StdSimplex.isEmbedding_toFun_comp_weights ℝ (Fin (n + 1))).t2Space

/-- The inverse of the projections, as a continuous map to a space of continuous maps. -/
private lemma exists_pair (k : ℕ) (A : SSet.{u}) :
    ∃ g : toTop.obj A ⟶ TopCat.of C(StdSimplex ℝ (Fin (k + 1)), toTop.obj (A ⊗ Δ[k])),
      ∀ x b, proj k A (g x b) = (x, b) := by
  let r (p : toTop.obj A × StdSimplex ℝ (Fin (k + 1))) : toTop.obj (A ⊗ Δ[k]) :=
    realizationProdPair A Δ[k] (p.1, ⦋k⦌.toTopHomeo.symm p.2)
  have hr (p) : proj k A (r p) = p := by
    have h := Equiv.ofBijective_apply_symm_apply _ (bijective_realizationProdComparison A Δ[k])
      (p.1, ⦋k⦌.toTopHomeo.symm p.2)
    have h₁ : toTop.map (fst A Δ[k]) (r p) = p.1 := congrArg Prod.fst h
    have h₂ : toTop.map (snd A Δ[k]) (r p) = ⦋k⦌.toTopHomeo.symm p.2 := congrArg Prod.snd h
    exact Prod.ext h₁ ((congrArg ⦋k⦌.toTopHomeo h₂).trans (⦋k⦌.toTopHomeo.apply_symm_apply p.2))
  obtain ⟨g, hg⟩ := exists_desc (X := A)
    (Z := TopCat.of C(StdSimplex ℝ (Fin (k + 1)), toTop.obj (A ⊗ Δ[k])))
    (fun {d} σ => (⟨fun p : StdSimplex ℝ (Fin (d.len + 1)) × StdSimplex ℝ (Fin (k + 1)) =>
        r (point σ p.1, p.2),
      continuous_realizationProdPair ((point σ).continuous.comp continuous_fst)
        (⦋k⦌.toTopHomeo.symm.continuous.comp continuous_snd)⟩ : C(_, _)).curry)
    (fun θ σ w => ContinuousMap.ext fun b => congrArg (fun x => r (x, b)) (point_map θ σ w))
  refine ⟨g, fun x b => ?_⟩
  obtain ⟨d, σ, a, rfl⟩ := exists_point x
  rw [hg]
  exact hr _

/-- The continuous map from the product of the realization of `A` with the standard simplex of
dimension `k` to the realization of `A ⊗ Δ[k]` whose composite with the projections is the identity.
-/
@[no_expose] def pair (k : ℕ) (A : SSet.{u}) :
    C(toTop.obj A × StdSimplex ℝ (Fin (k + 1)), toTop.obj (A ⊗ Δ[k])) :=
  (exists_pair k A).choose.hom.uncurry

/-- The projections of the point of the realization of `A ⊗ Δ[k]` corresponding to a point `p` of
the product are the components of `p`. -/
lemma proj_pair {A : SSet.{u}} (p : toTop.obj A × StdSimplex ℝ (Fin (k + 1))) :
    proj k A (pair k A p) = p := (exists_pair k A).choose_spec p.1 p.2

/-- The point of the realization of `A ⊗ Δ[k]` corresponding to the point of `σ` with barycentric
coordinates `a` and to the image of `a` under `θ` is the point of the simplex `(σ, θ)` with
barycentric coordinates `a`. -/
lemma pair_diag {A : SSet.{u}} {m : ℕ} (σ : A _⦋m⦌) (θ : (Δ[k] : SSet.{u}) _⦋m⦌)
    (a : StdSimplex ℝ (Fin (m + 1))) :
    pair k A (point σ a, a.map θ) = point (X := A ⊗ Δ[k]) (d := ⦋m⦌) (σ, θ) a :=
  (proj_bijective k A).injective ((proj_pair _).trans (proj_point A (m := m) (σ, θ) a).symm)

/-- The map from the product of the realization of `A` with a standard simplex to the realization of
`A ⊗ Δ[k]` is natural in the simplicial set `A`. -/
lemma pair_map {A B : SSet.{u}} (f : A ⟶ B) (x : toTop.obj A) (b : StdSimplex ℝ (Fin (k + 1))) :
    pair k B (toTop.map f x, b) = toTop.map (f ▷ Δ[k]) (pair k A (x, b)) := by
  apply (proj_bijective k B).injective
  rw [proj_map, proj_pair, proj_pair]

/-- The map from the product of the realization of `A` with a standard simplex to the realization of
`A ⊗ Δ[k]` is natural in the standard simplex. -/
lemma pair_map_simplex {A : SSet.{u}} {l : ℕ} (θ : ⦋k⦌ ⟶ ⦋l⦌) (x : toTop.obj A)
    (b : StdSimplex ℝ (Fin (k + 1))) :
    pair l A (x, b.map θ) = toTop.map (A ◁ SSet.stdSimplex.map θ) (pair k A (x, b)) := by
  apply (proj_bijective l A).injective
  have h := proj_pair (A := A) (x, b)
  rw [proj_pair]
  generalize pair k A (x, b) = z at h ⊢
  obtain ⟨⟨m⟩, σ, c, rfl⟩ := exists_point z
  rw [proj_point] at h
  obtain ⟨rfl, rfl⟩ := Prod.ext_iff.mp h
  rw [map_point, proj_point, StdSimplex.map_map]
  rfl

end ProductSimplex

end SSet
