/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.Category.ModuleCat.Abelian
public import Mathlib.Algebra.Category.ModuleCat.Colimits
public import Mathlib.AlgebraicTopology.FundamentalGroupoid.FundamentalGroup
public import Mathlib.AlgebraicTopology.SingularHomology.Basic
public import Mathlib.GroupTheory.Abelianization.Defs
public import Mathlib.LinearAlgebra.Dimension.Finrank

import Mathlib.Algebra.Category.Grp.Ulift
import Mathlib.Algebra.Category.ModuleCat.Ulift
import Mathlib.AlgebraicTopology.SimplicialSet.Homology.MapHomologicalComplex
import MathlibExt.Algebra.Homology.Functor
import MathlibExt.AlgebraicTopology.FundamentalGroupoid.FundamentalGroupIso
import MathlibExt.AlgebraicTopology.SingularHomology.Rationalization
import MathlibExt.Topology.Hurewicz

/-!
# The first rational Betti number and the fundamental group

For a path-connected space `X` the dimension of the first singular homology with rational
coefficients is the rank of the abelianization of the fundamental group
(`AlgebraicTopology.finrank_singularHomology_one`).

This combines the Hurewicz theorem in degree one with the comparison of rational and integral
homology. Both are available for spaces in the lowest universe. The result here holds for a small
space `X` in any universe: homeomorphic spaces in two universes have isomorphic singular homology,
since their singular simplices correspond, and enlarging the universe of the coefficients is an
exact functor that preserves coproducts.
-/

open CategoryTheory Limits Functor HomologicalComplex Opposite

universe w w' v v' u u'

namespace AlgebraicTopology

/-- Homeomorphic spaces, possibly in two universes, have isomorphic singular homology. -/
private noncomputable def singularHomologyIsoOfHomeomorph {C : Type u} [Category.{v} C]
    [Preadditive C] [HasCoproducts.{w} C] [HasCoproducts.{w'} C] [CategoryWithHomology C] (R : C)
    {X : Type w} {Y : Type w'} [TopologicalSpace X] [TopologicalSpace Y] (h : X ≃ₜ Y) (n : ℕ) :
    ((singularHomologyFunctor.{w} C n).obj R).obj (TopCat.of X) ≅
      ((singularHomologyFunctor.{w'} C n).obj R).obj (TopCat.of Y) :=
  let e (k : SimplexCategoryᵒᵖ) :
      (TopCat.toSSet.obj (TopCat.of X)).obj k ≃ (TopCat.toSSet.obj (TopCat.of Y)).obj k :=
    ((TopCat.of X).toSSetObjEquiv k).trans
      (((Homeomorph.refl _).continuousMapCongr h).trans ((TopCat.of Y).toSSetObjEquiv k).symm)
  let i : ((SimplicialObject.whiskering _ _).obj (sigmaConst.obj R)).obj
        (TopCat.toSSet.obj (TopCat.of X)) ≅
      ((SimplicialObject.whiskering _ _).obj (sigmaConst.obj R)).obj
        (TopCat.toSSet.obj (TopCat.of Y)) :=
    NatIso.ofComponents (fun k ↦ Sigma.whiskerEquiv (e k) fun _ ↦ Iso.refl R) (by
      intro k l f
      refine Sigma.hom_ext _ _ fun x ↦ ?_
      have h1 : e l ((TopCat.toSSet.obj (TopCat.of X)).map f x) =
          (TopCat.toSSet.obj (TopCat.of Y)).map f (e k x) := rfl
      simp [h1])
  (homologyFunctor C (.down ℕ) n).mapIso ((alternatingFaceMapComplex C).mapIso i)

/-- Singular homology commutes with additive functors that preserve homology and coproducts. -/
private noncomputable def singularHomologyFunctorCompIso {C : Type u} {D : Type u'}
    [Category.{v} C] [Category.{v'} D] [Abelian C] [Abelian D] [HasCoproducts.{w} C]
    [HasCoproducts.{w} D] (F : C ⥤ D) [F.Additive] [F.PreservesHomology]
    [∀ T : Type w, PreservesColimitsOfShape (Discrete T) F] (n : ℕ) (M : C) :
    (singularHomologyFunctor.{w} C n).obj M ⋙ F ≅
      (singularHomologyFunctor.{w} D n).obj (F.obj M) :=
  isoWhiskerLeft ((singularChainComplexFunctor.{w} C).obj M)
      (mapHomologyFunctorIso (c := .down ℕ) n F).symm ≪≫
    isoWhiskerRight (isoWhiskerLeft TopCat.toSSet (SSet.chainComplexFunctorObjCompMapIso F M))
      (homologyFunctor D (.down ℕ) n)

/-- Lifting modules to a larger universe preserves coproducts. -/
private lemma preservesColimitsOfShape_uliftFunctor (R : Type u) [Ring R] (T : Type v) :
    PreservesColimitsOfShape (Discrete T) (ModuleCat.uliftFunctor.{w, v} R) := by
  have : PreservesColimitsOfShape (Discrete T)
      (ModuleCat.uliftFunctor.{w, v} R ⋙ forget₂ (ModuleCat R) AddCommGrpCat) := by
    change PreservesColimitsOfShape (Discrete T)
      (forget₂ (ModuleCat R) AddCommGrpCat ⋙ AddCommGrpCat.uliftFunctor.{w, v})
    infer_instance
  exact preservesColimitsOfShape_of_reflects_of_preserves _
    (forget₂ (ModuleCat R) AddCommGrpCat)

/-- **The first rational Betti number and the fundamental group.** Let `X` be a path-connected
space, in any universe, whose underlying type is small, that is, in bijection with a type in the
lowest universe. For every point `x` of `X`, the dimension of the first singular homology of `X`
with rational coefficients equals the rank of the abelianization of the fundamental group of `X` at
`x`. Both numbers are `0` by convention if they are infinite. -/
public theorem finrank_singularHomology_one (X : Type u) [TopologicalSpace X] [Small.{0} X]
    [PathConnectedSpace X] (x : X) :
    Module.finrank ℚ (((singularHomologyFunctor (ModuleCat.{u} ℚ) 1).obj
      (ModuleCat.of ℚ (ULift.{u} ℚ))).obj (TopCat.of X)) =
    Module.finrank ℤ (Additive (Group.Abelianization (FundamentalGroup X x))) := by
  -- a homeomorphic space `Y` in the lowest universe
  let Y : Type := Shrink.{0} X
  let : TopologicalSpace Y := .coinduced (equivShrink X) inferInstance
  let h : X ≃ₜ Y := (equivShrink X).toHomeomorph fun s ↦ by rw [isOpen_coinduced]
  have : PathConnectedSpace Y := h.surjective.pathConnectedSpace h.continuous
  -- the two rational homology groups, and the integral homology of `Y`
  let H : ModuleCat.{0} ℚ :=
    ((singularHomologyFunctor.{0} (ModuleCat.{0} ℚ) 1).obj (ModuleCat.of ℚ ℚ)).obj (TopCat.of Y)
  let K : ModuleCat.{0} ℤ :=
    ((singularHomologyFunctor.{0} (ModuleCat.{0} ℤ) 1).obj (ModuleCat.of ℤ ℤ)).obj (TopCat.of Y)
  have : ∀ T : Type, PreservesColimitsOfShape (Discrete T) (ModuleCat.uliftFunctor.{u, 0} ℚ) :=
    preservesColimitsOfShape_uliftFunctor ℚ
  have h₁ : Module.finrank ℚ (((singularHomologyFunctor (ModuleCat.{u} ℚ) 1).obj
      (ModuleCat.of ℚ (ULift.{u} ℚ))).obj (TopCat.of X)) = Module.finrank ℚ H :=
    ((singularHomologyIsoOfHomeomorph _ h 1).toLinearEquiv.trans
      (((singularHomologyFunctorCompIso (ModuleCat.uliftFunctor.{u, 0} ℚ) 1
        (ModuleCat.of ℚ ℚ)).app (TopCat.of Y)).symm.toLinearEquiv.trans
          ULift.moduleEquiv)).finrank_eq
  have h₂ : Module.finrank ℚ H = Module.finrank ℤ K := by
    rw [Module.finrank, RationalHomology.rank_eq 1 (TopCat.of Y), Module.finrank]
  -- Hurewicz, for homology with values in abelian groups
  obtain ⟨e⟩ := MathlibExt.Topology.HurewiczWanted.Topology.Hurewicz.hurewicz_h1_abelianization
    Y (h x)
  let e' : (K : Type) ≃+ Additive (Group.Abelianization (FundamentalGroup Y (h x))) :=
    ((singularHomologyFunctorCompIso (forget₂ (ModuleCat.{0} ℤ) AddCommGrpCat.{0}) 1
      (ModuleCat.of ℤ ℤ)).app (TopCat.of Y)).addCommGroupIsoToAddEquiv.trans e.symm
  rw [h₁, h₂, e'.toIntLinearEquiv.finrank_eq]
  exact ((FundamentalGroup.mulEquivOfHomeomorphAt h x (h x) rfl).abelianizationCongr.toAdditive
    ).toIntLinearEquiv.finrank_eq.symm

end AlgebraicTopology
