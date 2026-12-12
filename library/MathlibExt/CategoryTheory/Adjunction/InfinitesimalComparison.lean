/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.CategoryTheory.Adjunction.Unique
public import Mathlib.CategoryTheory.Monad.Adjunction

/-!
# Comparing composite adjunctions along an adjunction

Let `a : U ⊣ I` with `U : C ⥤ R` and `I : R ⥤ C`, and let `aR : P ⊣ D` and `aA : P' ⊣ D'` be
adjunctions with `P : R ⥤ B`, `D : B ⥤ R`, `P' : C ⥤ B` and `D' : B ⥤ C`. An isomorphism
`p : U ⋙ P ≅ P'` transports the composite adjunction `a.comp aR : U ⋙ P ⊣ D ⋙ I` to an
adjunction `P' ⊣ D ⋙ I` (`Adjunction.ofNatIsoLeft`), and uniqueness of right adjoints gives the
discrete comparison `D ⋙ I ≅ D'`. Together with `p` it identifies the functor
`(U ⋙ P) ⋙ (D ⋙ I)` of the monad of `a.comp aR` with the functor `P' ⋙ D'` of the monad of
`aA`, carrying the unit of `a.comp aR` to the unit of `aA`. The resulting comparison
`infinitesimalToShape a aR aA p : U ⋙ I ⟶ P' ⋙ D'`, with components
`I.map (aR.unit.app (U.obj X))` followed by that identification, satisfies
`a.unit ≫ infinitesimalToShape a aR aA p = aA.unit`, stated with the monad units
`a.toMonad.η` and `aA.toMonad.η`.

Dually, let `b : I ⊣ V`, `bR : D ⊣ G` and `bA : D' ⊣ G'` with `G : R ⥤ B` and `G' : C ⥤ B`, and
let `δ : D ⋙ I ≅ D'` be any isomorphism. Transporting `bR.comp b : D ⋙ I ⊣ V ⋙ G` along `δ` and
using uniqueness of right adjoints gives the Gamma comparison `V ⋙ G ≅ G'`, and the comparison
`flatToInfinitesimal b bR bA δ : G' ⋙ D' ⟶ V ⋙ I` satisfies
`flatToInfinitesimal b bR bA δ ≫ b.counit = bA.counit`, stated with the comonad counits
`b.toComonad.ε` and `bA.toComonad.ε`.

No full faithfulness, product or limit hypothesis is used. The names refer to the case of
cohesive adjoint strings `π₀ ⊣ disc ⊣ Γ` on `R` and `C` over `B`, where these are the comparisons
of infinitesimal shape with shape and of flat with infinitesimal flat in Schreiber,
*Differential cohomology in a cohesive infinity-topos*, arXiv:1310.7930v1, Definition 3.5.4 and
Proposition 3.10.3; here the categories are ordinary and `p` is a hypothesis.
-/

@[expose] public section

noncomputable section

open CategoryTheory Functor

universe vC vR vB uC uR uB

namespace CategoryTheory.Adjunction.InfinitesimalComparison

variable {C : Type uC} [Category.{vC} C] {R : Type uR} [Category.{vR} R]
  {B : Type uB} [Category.{vB} B] {U : C ⥤ R} {I : R ⥤ C}
  {P : R ⥤ B} {D : B ⥤ R} {P' : C ⥤ B} {D' : B ⥤ C}

section Shape

variable (a : U ⊣ I) (aR : P ⊣ D) (aA : P' ⊣ D') (p : U ⋙ P ≅ P')

/-- The discrete comparison `D ⋙ I ≅ D'`: the uniqueness isomorphism
`((a.comp aR).ofNatIsoLeft p).rightAdjointUniq aA` between two right adjoints of `P'`, where
`(a.comp aR).ofNatIsoLeft p : P' ⊣ D ⋙ I` transports the composite adjunction along `p`. -/
def discreteComparison : D ⋙ I ≅ D' :=
  ((a.comp aR).ofNatIsoLeft p).rightAdjointUniq aA

/-- The component of `(discreteComparison a aR aA p).hom` at `Z : B` is the transpose under
`aA` of the counit of `(a.comp aR).ofNatIsoLeft p` at `Z`. -/
theorem discreteComparison_hom_app (Z : B) :
    (discreteComparison a aR aA p).hom.app Z =
      aA.homEquiv ((D ⋙ I).obj Z) Z (((a.comp aR).ofNatIsoLeft p).counit.app Z) := by
  apply (aA.homEquiv ((D ⋙ I).obj Z) Z).symm.injective
  rw [discreteComparison, Adjunction.homEquiv_symm_rightAdjointUniq_hom_app,
    Equiv.symm_apply_apply]

/-- The component of `(discreteComparison a aR aA p).inv` at `Z : B` is the transpose under
`(a.comp aR).ofNatIsoLeft p` of the counit of `aA` at `Z`. -/
theorem discreteComparison_inv_app (Z : B) :
    (discreteComparison a aR aA p).inv.app Z =
      ((a.comp aR).ofNatIsoLeft p).homEquiv (D'.obj Z) Z (aA.counit.app Z) := by
  apply (((a.comp aR).ofNatIsoLeft p).homEquiv (D'.obj Z) Z).symm.injective
  rw [discreteComparison, Adjunction.rightAdjointUniq_inv_app,
    Adjunction.homEquiv_symm_rightAdjointUniq_hom_app, Equiv.symm_apply_apply]

/-- The isomorphism `isoWhiskerRight p (D ⋙ I) ≪≫ isoWhiskerLeft P' (discreteComparison a aR aA p)`
from `(U ⋙ P) ⋙ (D ⋙ I)`, the functor of the monad of `a.comp aR`, to `P' ⋙ D'`, the functor of
the monad of `aA`. -/
def shapeComparisonIso : (a.comp aR).toMonad.toFunctor ≅ aA.toMonad.toFunctor :=
  isoWhiskerRight p (D ⋙ I) ≪≫ isoWhiskerLeft P' (discreteComparison a aR aA p)

/-- The component of `(shapeComparisonIso a aR aA p).hom` at `X` is
`(D ⋙ I).map (p.hom.app X) ≫ (discreteComparison a aR aA p).hom.app (P'.obj X)`. -/
theorem shapeComparisonIso_hom_app (X : C) :
    (shapeComparisonIso a aR aA p).hom.app X =
      (D ⋙ I).map (p.hom.app X) ≫ (discreteComparison a aR aA p).hom.app (P'.obj X) := rfl

/-- The component of `(shapeComparisonIso a aR aA p).inv` at `X` is
`(discreteComparison a aR aA p).inv.app (P'.obj X) ≫ (D ⋙ I).map (p.inv.app X)`. -/
theorem shapeComparisonIso_inv_app (X : C) :
    (shapeComparisonIso a aR aA p).inv.app X =
      (discreteComparison a aR aA p).inv.app (P'.obj X) ≫ (D ⋙ I).map (p.inv.app X) := rfl

/-- The natural transformation `U ⋙ I ⟶ (U ⋙ P) ⋙ (D ⋙ I)` with components
`I.map (aR.unit.app (U.obj X))`. -/
def embeddedShapeUnit : a.toMonad.toFunctor ⟶ (a.comp aR).toMonad.toFunctor where
  app X := I.map (aR.unit.app (U.obj X))
  naturality {X Y} f := by
    change I.map (U.map f) ≫ I.map (aR.unit.app (U.obj Y)) =
      I.map (aR.unit.app (U.obj X)) ≫ I.map (D.map (P.map (U.map f)))
    rw [← I.map_comp, ← I.map_comp]
    exact congrArg I.map (aR.unit.naturality (U.map f))

/-- The unit `a.unit` of the monad of `a` followed by `embeddedShapeUnit a aR` is the unit of
the composite adjunction: `a.toMonad.η ≫ embeddedShapeUnit a aR = (a.comp aR).toMonad.η`. -/
theorem unit_comp_embeddedShapeUnit :
    a.toMonad.η ≫ embeddedShapeUnit a aR = (a.comp aR).toMonad.η := by
  ext X
  exact (a.comp_unit_app aR X).symm

/-- `(shapeComparisonIso a aR aA p).hom` carries the unit of `a.comp aR` to the unit of `aA`:
`(a.comp aR).toMonad.η ≫ (shapeComparisonIso a aR aA p).hom = aA.toMonad.η`. -/
theorem unit_comp_shapeComparisonIso :
    (a.comp aR).toMonad.η ≫ (shapeComparisonIso a aR aA p).hom = aA.toMonad.η := by
  ext X
  have h := Adjunction.unit_rightAdjointUniq_hom_app ((a.comp aR).ofNatIsoLeft p) aA X
  change ((a.comp aR).unit.app X ≫ (D ⋙ I).map (p.hom.app X)) ≫
      (discreteComparison a aR aA p).hom.app (P'.obj X) = aA.unit.app X at h
  change (a.comp aR).unit.app X ≫ ((D ⋙ I).map (p.hom.app X) ≫
      (discreteComparison a aR aA p).hom.app (P'.obj X)) = aA.unit.app X
  exact (Category.assoc _ _ _).symm.trans h

/-- The comparison `U ⋙ I ⟶ P' ⋙ D'` from the monad of `a` to the monad of `aA`:
`embeddedShapeUnit a aR ≫ (shapeComparisonIso a aR aA p).hom`. -/
def infinitesimalToShape : a.toMonad.toFunctor ⟶ aA.toMonad.toFunctor :=
  embeddedShapeUnit a aR ≫ (shapeComparisonIso a aR aA p).hom

/-- The unit of `aA` factors through the unit of `a`:
`a.toMonad.η ≫ infinitesimalToShape a aR aA p = aA.toMonad.η`, the monad units being `a.unit`
and `aA.unit`. -/
@[reassoc (attr := simp)]
theorem unit_infinitesimalToShape :
    a.toMonad.η ≫ infinitesimalToShape a aR aA p = aA.toMonad.η := by
  rw [infinitesimalToShape, ← Category.assoc, unit_comp_embeddedShapeUnit,
    unit_comp_shapeComparisonIso]

/-- The component of `infinitesimalToShape a aR aA p` at `X` is
`I.map (aR.unit.app (U.obj X)) ≫ (D ⋙ I).map (p.hom.app X) ≫
(discreteComparison a aR aA p).hom.app (P'.obj X)`. -/
theorem infinitesimalToShape_app (X : C) :
    (infinitesimalToShape a aR aA p).app X = I.map (aR.unit.app (U.obj X)) ≫
      (D ⋙ I).map (p.hom.app X) ≫ (discreteComparison a aR aA p).hom.app (P'.obj X) := rfl

end Shape

section Flat

variable {V : C ⥤ R} {G : R ⥤ B} {G' : C ⥤ B}
  (b : I ⊣ V) (bR : D ⊣ G) (bA : D' ⊣ G') (δ : D ⋙ I ≅ D')

/-- The Gamma comparison `V ⋙ G ≅ G'`: the uniqueness isomorphism
`((bR.comp b).ofNatIsoLeft δ).rightAdjointUniq bA` between two right adjoints of `D'`, where
`(bR.comp b).ofNatIsoLeft δ : D' ⊣ V ⋙ G` transports the composite adjunction along `δ`. -/
def gammaComparison : V ⋙ G ≅ G' :=
  ((bR.comp b).ofNatIsoLeft δ).rightAdjointUniq bA

/-- The component of `(gammaComparison b bR bA δ).hom` at `X` is the transpose under `bA` of
the counit of `(bR.comp b).ofNatIsoLeft δ` at `X`. -/
theorem gammaComparison_hom_app (X : C) :
    (gammaComparison b bR bA δ).hom.app X =
      bA.homEquiv ((V ⋙ G).obj X) X (((bR.comp b).ofNatIsoLeft δ).counit.app X) := by
  apply (bA.homEquiv ((V ⋙ G).obj X) X).symm.injective
  rw [gammaComparison, Adjunction.homEquiv_symm_rightAdjointUniq_hom_app,
    Equiv.symm_apply_apply]

/-- The component of `(gammaComparison b bR bA δ).inv` at `X` is the transpose under
`(bR.comp b).ofNatIsoLeft δ` of the counit of `bA` at `X`. -/
theorem gammaComparison_inv_app (X : C) :
    (gammaComparison b bR bA δ).inv.app X =
      ((bR.comp b).ofNatIsoLeft δ).homEquiv (G'.obj X) X (bA.counit.app X) := by
  apply (((bR.comp b).ofNatIsoLeft δ).homEquiv (G'.obj X) X).symm.injective
  rw [gammaComparison, Adjunction.rightAdjointUniq_inv_app,
    Adjunction.homEquiv_symm_rightAdjointUniq_hom_app, Equiv.symm_apply_apply]

/-- The isomorphism `isoWhiskerRight (gammaComparison b bR bA δ) (D ⋙ I) ≪≫ isoWhiskerLeft G' δ`
from `(V ⋙ G) ⋙ (D ⋙ I)`, the functor of the comonad of `bR.comp b`, to `G' ⋙ D'`, the functor of
the comonad of `bA`. -/
def flatComparisonIso : (bR.comp b).toComonad.toFunctor ≅ bA.toComonad.toFunctor :=
  isoWhiskerRight (gammaComparison b bR bA δ) (D ⋙ I) ≪≫ isoWhiskerLeft G' δ

/-- The component of `(flatComparisonIso b bR bA δ).hom` at `X` is
`(D ⋙ I).map ((gammaComparison b bR bA δ).hom.app X) ≫ δ.hom.app (G'.obj X)`. -/
theorem flatComparisonIso_hom_app (X : C) :
    (flatComparisonIso b bR bA δ).hom.app X =
      (D ⋙ I).map ((gammaComparison b bR bA δ).hom.app X) ≫ δ.hom.app (G'.obj X) := rfl

/-- The component of `(flatComparisonIso b bR bA δ).inv` at `X` is
`δ.inv.app (G'.obj X) ≫ (D ⋙ I).map ((gammaComparison b bR bA δ).inv.app X)`. -/
theorem flatComparisonIso_inv_app (X : C) :
    (flatComparisonIso b bR bA δ).inv.app X =
      δ.inv.app (G'.obj X) ≫ (D ⋙ I).map ((gammaComparison b bR bA δ).inv.app X) := rfl

/-- The natural transformation `(V ⋙ G) ⋙ (D ⋙ I) ⟶ V ⋙ I` with components
`I.map (bR.counit.app (V.obj X))`. -/
def embeddedFlatCounit : (bR.comp b).toComonad.toFunctor ⟶ b.toComonad.toFunctor where
  app X := I.map (bR.counit.app (V.obj X))
  naturality {X Y} f := by
    change I.map (D.map (G.map (V.map f))) ≫ I.map (bR.counit.app (V.obj Y)) =
      I.map (bR.counit.app (V.obj X)) ≫ I.map (V.map f)
    rw [← I.map_comp, ← I.map_comp]
    exact congrArg I.map (bR.counit.naturality (V.map f))

/-- `embeddedFlatCounit b bR` followed by the counit `b.counit` of the comonad of `b` is the
counit of the composite adjunction:
`embeddedFlatCounit b bR ≫ b.toComonad.ε = (bR.comp b).toComonad.ε`. -/
theorem embeddedFlatCounit_comp_counit :
    embeddedFlatCounit b bR ≫ b.toComonad.ε = (bR.comp b).toComonad.ε := by
  ext X
  exact (bR.comp_counit_app b X).symm

/-- `(flatComparisonIso b bR bA δ).hom` carries the counit of `bR.comp b` to the counit of `bA`:
`(flatComparisonIso b bR bA δ).hom ≫ bA.toComonad.ε = (bR.comp b).toComonad.ε`. -/
theorem flatComparisonIso_hom_comp_counit :
    (flatComparisonIso b bR bA δ).hom ≫ bA.toComonad.ε = (bR.comp b).toComonad.ε := by
  ext X
  have h := Adjunction.rightAdjointUniq_hom_app_counit ((bR.comp b).ofNatIsoLeft δ) bA X
  change D'.map ((gammaComparison b bR bA δ).hom.app X) ≫ bA.counit.app X =
      δ.inv.app ((V ⋙ G).obj X) ≫ (bR.comp b).counit.app X at h
  change ((D ⋙ I).map ((gammaComparison b bR bA δ).hom.app X) ≫ δ.hom.app (G'.obj X)) ≫
      bA.counit.app X = _
  calc
    _ = δ.hom.app ((V ⋙ G).obj X) ≫
        (D'.map ((gammaComparison b bR bA δ).hom.app X) ≫ bA.counit.app X) := by
      rw [δ.hom.naturality, Category.assoc]
    _ = δ.hom.app ((V ⋙ G).obj X) ≫
        (δ.inv.app ((V ⋙ G).obj X) ≫ (bR.comp b).counit.app X) := congrArg (fun k ↦ _ ≫ k) h
    _ = (bR.comp b).counit.app X := by rw [← Category.assoc, Iso.hom_inv_id_app, Category.id_comp]

/-- `(flatComparisonIso b bR bA δ).inv ≫ (bR.comp b).toComonad.ε = bA.toComonad.ε`. -/
theorem flatComparisonIso_inv_comp_counit :
    (flatComparisonIso b bR bA δ).inv ≫ (bR.comp b).toComonad.ε = bA.toComonad.ε := by
  rw [← flatComparisonIso_hom_comp_counit, ← Category.assoc, Iso.inv_hom_id, Category.id_comp]

/-- The comparison `G' ⋙ D' ⟶ V ⋙ I` from the comonad of `bA` to the comonad of `b`:
`(flatComparisonIso b bR bA δ).inv ≫ embeddedFlatCounit b bR`. -/
def flatToInfinitesimal : bA.toComonad.toFunctor ⟶ b.toComonad.toFunctor :=
  (flatComparisonIso b bR bA δ).inv ≫ embeddedFlatCounit b bR

/-- The component of `flatToInfinitesimal b bR bA δ` at `X` is
`(flatComparisonIso b bR bA δ).inv.app X ≫ I.map (bR.counit.app (V.obj X))`. -/
theorem flatToInfinitesimal_app (X : C) :
    (flatToInfinitesimal b bR bA δ).app X =
      (flatComparisonIso b bR bA δ).inv.app X ≫ I.map (bR.counit.app (V.obj X)) := rfl

/-- The counit of `bA` factors through the counit of `b`:
`flatToInfinitesimal b bR bA δ ≫ b.toComonad.ε = bA.toComonad.ε`, the comonad counits being
`b.counit` and `bA.counit`, for every isomorphism `δ : D ⋙ I ≅ D'`. -/
@[reassoc (attr := simp)]
theorem flatToInfinitesimal_comp_counit :
    flatToInfinitesimal b bR bA δ ≫ b.toComonad.ε = bA.toComonad.ε := by
  rw [flatToInfinitesimal, Category.assoc, embeddedFlatCounit_comp_counit,
    flatComparisonIso_inv_comp_counit]

end Flat

end CategoryTheory.Adjunction.InfinitesimalComparison
