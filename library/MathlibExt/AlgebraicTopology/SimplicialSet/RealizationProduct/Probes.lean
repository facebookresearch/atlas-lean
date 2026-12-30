/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.AlgebraicTopology.SimplicialSet.RealizationProduct.Underlying
import MathlibExt.Topology.Convenient.StdSimplexProductCellGluing
import Mathlib.Geometry.Convex.ConvexSpace.CompactSpaceStdSimplex
import Mathlib.Topology.CompactOpen

/-!
# The inverse realization comparison on locally compact spaces

For any simplicial sets `X` and `Y` and locally compact space `K`, continuous maps
`K → |X|` and `K → |Y|` give a continuous map `K → |X ⊗ Y|` with those projections.
No compactness or Hausdorff hypothesis on `K` is required.
-/

public noncomputable section

open CategoryTheory Limits Convexity MonoidalCategory Topology
open scoped Simplicial

namespace SSet

universe u v

/-- The unique point in the realization of a product with the prescribed two projections. -/
@[expose] def realizationProdPair (X Y : SSet.{u}) : |X| × |Y| → |X ⊗ Y| :=
  (Equiv.ofBijective _ (bijective_realizationProdComparison X Y)).symm

private theorem pair_natural {X X' Y Y' : SSet.{u}} (f : X ⟶ X') (g : Y ⟶ Y')
    (x : |X|) (y : |Y|) : realizationProdPair X' Y' (toTop.map f x, toTop.map g y) =
      toTop.map (f ⊗ₘ g) (realizationProdPair X Y (x, y)) := by
  apply (bijective_realizationProdComparison X' Y').injective
  refine (Equiv.ofBijective_apply_symm_apply _ (bijective_realizationProdComparison X' Y')
    (toTop.map f x, toTop.map g y)).trans ?_
  symm
  change (toTop.map (f ⊗ₘ g) ≫ CartesianMonoidalCategory.prodComparison toTop X' Y')
    (realizationProdPair X Y (x, y)) = _
  rw [CartesianMonoidalCategory.prodComparison_natural, ConcreteCategory.comp_apply]
  exact congrArg (fun p : |X| × |Y| => (toTop.map f p.1, toTop.map g p.2))
    (Equiv.ofBijective_apply_symm_apply _ (bijective_realizationProdComparison X Y) (x, y))

private theorem pair_std (n m : ℕ) : Continuous (realizationProdPair (Δ[n] : SSet.{u}) Δ[m]) := by
  let e := (SimplexCategory.toTopHomeo.{u} ⦋n⦌).symm.prodCongr
    (SimplexCategory.toTopHomeo.{u} ⦋m⦌).symm
  apply (e.isQuotientMap.continuous_iff).2
  apply ((isQuotientMap_shuffleGluingCoverMap n m).continuous_iff).2
  rw [continuous_sigma_iff]
  intro S
  let a : ⦋n + m⦌ ⟶ ⦋n⦌ := SimplexCategory.Hom.mk ⟨S.projA, S.monoA⟩
  let b : ⦋n + m⦌ ⟶ ⦋m⦌ := SimplexCategory.Hom.mk ⟨S.projB, S.monoB⟩
  let c := CartesianMonoidalCategory.lift (SSet.stdSimplex.{u}.map a) (SSet.stdSimplex.{u}.map b)
  apply ((toTop.map c).hom.continuous.comp (SimplexCategory.toTopHomeo _).symm.continuous).congr
  intro t
  symm
  apply (bijective_realizationProdComparison _ _).injective
  refine (Equiv.ofBijective_apply_symm_apply _ (bijective_realizationProdComparison Δ[n] Δ[m])
    (e (shuffleCell S t))).trans ?_
  apply Prod.ext
  · change ⦋n⦌.toTopHomeo.symm (StdSimplex.map a t) =
      toTop.map (CartesianMonoidalCategory.fst _ _) (toTop.map c _)
    rw [SimplexCategory.toTopHomeo_symm_naturality_apply, ← ConcreteCategory.comp_apply,
      ← toTop.map_comp, CartesianMonoidalCategory.lift_fst]
  · change ⦋m⦌.toTopHomeo.symm (StdSimplex.map b t) =
      toTop.map (CartesianMonoidalCategory.snd _ _) (toTop.map c _)
    rw [SimplexCategory.toTopHomeo_symm_naturality_apply, ← ConcreteCategory.comp_apply,
      ← toTop.map_comp, CartesianMonoidalCategory.lift_snd]

private theorem continuous_from_realization_prod {X : SSet.{u}} {K Z : Type*}
    [TopologicalSpace K] [LocallyCompactSpace K] [TopologicalSpace Z] (g : |X| × K → Z)
    (hg : ∀ (n : SimplexCategory) (a : stdSimplex.obj n ⟶ X),
      Continuous (fun p : |stdSimplex.obj n| × K => g (toTop.map a p.1, p.2))) :
    Continuous g := by
  let c := toTop.mapCocone (Functor.Elements.uliftYonedaCocone.{u} X)
  let hc := isColimitOfPreserves toTop (Functor.Elements.isColimitUliftYonedaCocone.{u} X)
  let D := (Functor.Elements.π X).leftOp ⋙ stdSimplex.{u} ⋙ toTop
  let q : (Σ j, D.obj j) → |X| := fun x => c.ι.app x.1 x.2
  let htypes := isColimitOfPreserves (forget TopCat) hc
  have hq : IsQuotientMap q := by
    refine ⟨.of_isOpen_preimage_iff_isOpen (fun s => ?_), ?_⟩
    · rw [TopCat.isOpen_iff_of_isColimit c hc s, isOpen_sigma_iff]
      rfl
    · intro x
      obtain ⟨j, t, ht⟩ := Types.jointly_surjective_of_isColimit htypes x
      exact ⟨⟨j, t⟩, ht⟩
  apply hq.continuous_lift_prod_left
  let e := Homeomorph.sigmaProdDistrib (X := fun j => (D.obj j : Type u)) (Y := K)
  apply e.symm.isQuotientMap.continuous_iff.2
  rw [continuous_sigma_iff]
  intro j
  exact hg j.unop.obj.unop (SSet.yonedaEquiv.symm j.unop.val)

private theorem continuous_pair_simplex (X Y : SSet.{u}) (n : SimplexCategory)
    (a : stdSimplex.obj n ⟶ X) :
    Continuous (fun p : |Y| × |stdSimplex.obj n| =>
      realizationProdPair X Y (toTop.map a p.2, p.1)) := by
  have hCompact : CompactSpace |stdSimplex.{u}.obj n| := n.toTopHomeo.symm.compactSpace
  have hStdHausdorff : T2Space (StdSimplex ℝ (Fin (n.len + 1))) :=
    (StdSimplex.isEmbedding_toFun_comp_weights ℝ _).t2Space
  have hHausdorff : T2Space |stdSimplex.{u}.obj n| := n.toTopHomeo.symm.t2Space
  apply continuous_from_realization_prod
  intro m b
  have hstd := (pair_std.{u} n.len m.len).comp continuous_swap
  apply ((toTop.map (a ⊗ₘ b)).hom.continuous.comp hstd).congr
  intro p
  exact (pair_natural a b p.2 p.1).symm

/-- If `K` is locally compact, continuous maps `f : K → |X|` and `g : K → |Y|` give a
continuous map from `K` into `|X ⊗ Y|` by pairing their values. -/
theorem continuous_realizationProdPair {K : Type v} [TopologicalSpace K] [LocallyCompactSpace K]
    {X Y : SSet.{u}} {f : K → |X|} {g : K → |Y|} (hf : Continuous f) (hg : Continuous g) :
    Continuous (fun t => realizationProdPair X Y (f t, g t)) := by
  have H : Continuous fun p : |X| × K => realizationProdPair X Y (p.1, g p.2) := by
    apply continuous_from_realization_prod
    intro n a
    exact (continuous_pair_simplex X Y n a).comp ((hg.comp continuous_snd).prodMk continuous_fst)
  exact H.comp (hf.prodMk continuous_id)

end SSet
