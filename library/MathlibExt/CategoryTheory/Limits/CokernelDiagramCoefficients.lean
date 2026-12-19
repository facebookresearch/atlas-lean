/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.CategoryTheory.Limits.CokernelDiagramTargetTransport
public import Mathlib.CategoryTheory.Endomorphism

/-!
# Coefficients on cokernel cocones and colimits

An additive functor induces a ring map on endomorphisms. Applying this to the
colimit functor transports any coefficient action on a diagram. Compatible
cocone factorizations and the cokernel-colimit chart are equivariant for the
given diagram actions. Target preservation isomorphisms retain these actions.
-/

@[expose] public noncomputable section

set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits

universe v u vD uD vJ uJ uB

namespace CategoryTheory.Functor

variable {C : Type u} [Category.{v} C] [Preadditive C]
  {D : Type uD} [Category.{vD} D] [Preadditive D]
  (L : C ⥤ D) [L.Additive]

/-- The endomorphism map of an additive functor is a ring homomorphism. -/
def mapEndRingHom (X : C) : End X →+* End (L.obj X) where
  toFun e := L.mapEnd e
  map_one' := (L.mapEnd : End X →* End (L.obj X)).map_one
  map_mul' e e' := (L.mapEnd : End X →* End (L.obj X)).map_mul e e'
  map_zero' := by
    apply End.ext
    change L.map (0 : X ⟶ X) = 0
    exact L.map_zero
  map_add' e e' := by
    apply End.ext
    change L.map (e.asHom + e'.asHom) = L.map e.asHom + L.map e'.asHom
    exact L.map_add

/-- The underlying morphism of the endomorphism ring map is the functor image. -/
@[simp]
theorem mapEndRingHom_asHom {X : C} (e : End X) :
    (L.mapEndRingHom X e).asHom = L.map e.asHom := rfl

/-- A natural transformation intertwines the induced endomorphism maps. -/
theorem mapEndRingHom_naturality {L' : C ⥤ D} [L'.Additive]
    (η : L ⟶ L') {X : C} (e : End X) :
    (L.mapEndRingHom X e).asHom ≫ η.app X =
      η.app X ≫ (L'.mapEndRingHom X e).asHom :=
  η.naturality e.asHom

/-- The identity functor induces the identity endomorphism ring map. -/
theorem mapEndRingHom_id (X : C) :
    (𝟭 C).mapEndRingHom X = RingHom.id (End X) := by
  apply RingHom.ext
  intro e
  apply End.ext
  rfl

/-- Endomorphism ring maps compose in the same order as the functors. -/
theorem mapEndRingHom_comp {E : Type*} [Category* E] [Preadditive E]
    (K : D ⥤ E) [K.Additive] (X : C) :
    (L ⋙ K).mapEndRingHom X =
      (K.mapEndRingHom (L.obj X)).comp (L.mapEndRingHom X) := by
  apply RingHom.ext
  intro e
  apply End.ext
  rfl

end CategoryTheory.Functor

namespace CategoryTheory.Limits.CokernelDiagram

variable {C : Type u} [Category.{v} C] [Preadditive C]
  {J : Type uJ} [Category.{vJ} J]
  {B : Type uB} [Ring B]
  {X Y : J ⥤ C} {α : X ⟶ Y}
  (c : CokernelCofork α)
  (hc : ∀ j : J, IsColimit (c.map ((evaluation J C).obj j)))
  (θX : B →+* End X) (θY : B →+* End Y) (θQ : B →+* End c.pt)
  (hα : ∀ b, (θX b).asHom ≫ α = α ≫ (θY b).asHom)
  (hπ : ∀ b, (θY b).asHom ≫ c.π = c.π ≫ (θQ b).asHom)

include hπ in
/-- Factoring an equivariant cocone through the quotient retains equivariance. -/
theorem descLegs_equivariant {W : C} (t : B →+* End W)
    (k : Y ⟶ (Functor.const J).obj W) (hk : α ≫ k = 0)
    (he : ∀ b, (θY b).asHom ≫ k = k ≫ (Functor.const J).map (t b).asHom) (b : B) :
    (θQ b).asHom ≫ descLegs c hc k hk =
      descLegs c hc k hk ≫ (Functor.const J).map (t b).asHom := by
  apply Cofork.IsColimit.hom_ext (pointwiseIsColimit c hc)
  calc
    c.π ≫ ((θQ b).asHom ≫ descLegs c hc k hk) =
        ((θY b).asHom ≫ c.π) ≫ descLegs c hc k hk := by
      rw [← Category.assoc, ← hπ b]
    _ = (θY b).asHom ≫ k := by rw [Category.assoc, π_descLegs]
    _ = k ≫ (Functor.const J).map (t b).asHom := he b
    _ = c.π ≫ (descLegs c hc k hk ≫ (Functor.const J).map (t b).asHom) := by
      rw [← Category.assoc, π_descLegs]

variable [HasColimitsOfShape J C]

/-- Every colimit leg intertwines the original coefficient and its colimit action. -/
theorem colimitCoefficient_sourceLeg (Q : J ⥤ C) (θ : B →+* End Q) (b : B) (j : J) :
    colimit.ι Q j ≫ ((colim.mapEndRingHom Q).comp θ b).asHom =
      (θ b).asHom.app j ≫ colimit.ι Q j := by
  change colimit.ι Q j ≫ colim.map (θ b).asHom = _
  exact colimit.ι_map (θ b).asHom j

include hπ in
/-- The colimit quotient projection is equivariant for the transported actions. -/
theorem colimitCoefficient_projection (b : B) :
    ((colim.mapEndRingHom Y).comp θY b).asHom ≫ colim.map c.π =
      colim.map c.π ≫ ((colim.mapEndRingHom c.pt).comp θQ b).asHom := by
  change colim.map (θY b).asHom ≫ colim.map c.π =
    colim.map c.π ≫ colim.map (θQ b).asHom
  rw [← Functor.map_comp, hπ b, Functor.map_comp]

include hα in
/-- The colimit comparison is equivariant for the transported source and target actions. -/
theorem colimitCoefficient_comparison (b : B) :
    ((colim.mapEndRingHom X).comp θX b).asHom ≫ colim.map α =
      colim.map α ≫ ((colim.mapEndRingHom Y).comp θY b).asHom := by
  change colim.map (θX b).asHom ≫ colim.map α =
    colim.map α ≫ colim.map (θY b).asHom
  rw [← Functor.map_comp, hα b, Functor.map_comp]

include hπ in
/-- Factoring an equivariant map out of the colimit quotient retains equivariance. -/
theorem colimitDesc_equivariant {W : C} (t : B →+* End W)
    (k : colimit Y ⟶ W) (hk : colim.map α ≫ k = 0)
    (he : ∀ b, ((colim.mapEndRingHom Y).comp θY b).asHom ≫ k =
      k ≫ (t b).asHom) (b : B) :
    ((colim.mapEndRingHom c.pt).comp θQ b).asHom ≫ colimitDesc c hc k hk =
      colimitDesc c hc k hk ≫ (t b).asHom := by
  apply Cofork.IsColimit.hom_ext (colimitIsColimit c hc)
  calc
    colim.map c.π ≫ (((colim.mapEndRingHom c.pt).comp θQ b).asHom ≫
        colimitDesc c hc k hk) =
        (((colim.mapEndRingHom Y).comp θY b).asHom ≫ colim.map c.π) ≫
          colimitDesc c hc k hk := by
      rw [← Category.assoc, ← colimitCoefficient_projection c θY θQ hπ b]
    _ = ((colim.mapEndRingHom Y).comp θY b).asHom ≫ k := by
      rw [Category.assoc, colimitMap_π_desc]
    _ = k ≫ (t b).asHom := he b
    _ = colim.map c.π ≫ (colimitDesc c hc k hk ≫ (t b).asHom) := by
      rw [← Category.assoc, colimitMap_π_desc]

variable [HasCokernel (colim.map α)]

include hπ in
/-- The chosen cokernel chart is equivariant for the maps induced by the coefficient square. -/
theorem colimitPointIso_coefficient (b : B) :
    cokernel.map (colim.map α) (colim.map α)
        (((colim.mapEndRingHom X).comp θX b).asHom)
        (((colim.mapEndRingHom Y).comp θY b).asHom)
        (colimitCoefficient_comparison θX θY hα b).symm ≫
        (colimitPointIso c hc).hom =
      (colimitPointIso c hc).hom ≫
        ((colim.mapEndRingHom c.pt).comp θQ b).asHom :=
  colimitPointIso_hom_naturality c c hc hc
    (θX b).asHom (θY b).asHom (θQ b).asHom (hα b).symm (hπ b).symm

section Target

variable {D : Type uD} [Category.{vD} D] [Preadditive D]
  [HasColimitsOfShape J D] (L : C ⥤ D) [L.Additive]
  (Q : J ⥤ C) (θ : B →+* End Q) [PreservesColimit Q L]

/-- Target preservation isomorphisms intertwine the colimit coefficient actions. -/
theorem colimitCoefficient_target (b : B) :
    L.map (((colim.mapEndRingHom Q).comp θ b).asHom) ≫
        (preservesColimitIso L Q).hom =
      (preservesColimitIso L Q).hom ≫
        ((colim.mapEndRingHom (Q ⋙ L)).comp
          ((((Functor.whiskeringRight J C D).obj L).mapEndRingHom Q).comp θ) b).asHom :=
  targetColimitSquare (α := (θ b).asHom) L

end Target

end CategoryTheory.Limits.CokernelDiagram
