/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.AlgebraicGeometry.PerfectoidClopenParts
public import MathlibExt.AlgebraicGeometry.PerfectoidVDescent.AffineRepresentable
public import MathlibExt.AlgebraicGeometry.RelativePerfectoidBases

/-!
# An affine perfectoid base as a global perfectoid base

Let `S` be an affinoid perfectoid of characteristic `p` whose plus ring is an algebra over the
residue field of a mixed-characteristic local field `E`. The presheaf represented by `S` is a
v-sheaf, so the sheafification `affineSheaf p S.pair` has `P ⟶ S.pair` as its `P`-points. This
v-sheaf is a perfectoid space with one chart, the identity, and each point `f : P ⟶ S.pair` gives
the plus ring of `P` the scalars of `S` along `f`.
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
@[expose] public noncomputable section

namespace WantedExt.AlgebraicGeometry.RelativeFFCurves

open _root_.CategoryTheory _root_.CategoryTheory.Limits Opposite
open MathlibExt.AlgebraicGeometry
open AffinePerfectoidVSite PerfectoidDiamondModels PerfectoidLocalModels
open LocalWittCoefficientFields RelativeFarguesFontaineRings RelativePerfectoidBases

variable (p : ℕ) [Fact p.Prime]

section Points

variable {p} {P P' Q : Affine p}

private abbrev unit (Q : Affine p) :
    yoneda.obj Q ⋙ liftTypes ⟶ (affineSheaf p Q).obj :=
  toSheafify (AffinePerfectoidVSite.topology p) (yoneda.obj Q ⋙ liftTypes)

private instance isIso_unit (Q : Affine p) : IsIso (unit Q) :=
  isIso_toSheafify _
    (WantedExt.AlgebraicGeometry.PerfectoidVDescent.affineRepresentableIsVSheaf p Q)

-- The morphism of affinoid perfectoids given by a point of `affineSheaf p Q`.
private def pointMap (x : (affineSheaf p Q).obj.obj (op P)) : P ⟶ Q :=
  ((inv (unit Q)).app (op P) x).down

private theorem pointMap_affinePoint (f : P ⟶ Q) : pointMap (affinePoint p f) = f :=
  congrArg ULift.down (congrFun (congrArg (fun a ↦ a.app (op P)) (IsIso.hom_inv_id (unit Q)))
    (ULift.up f))

private theorem affinePoint_pointMap (x : (affineSheaf p Q).obj.obj (op P)) :
    affinePoint p (pointMap x) = x :=
  congrFun (congrArg (fun a ↦ a.app (op P)) (IsIso.inv_hom_id (unit Q))) x

private theorem pointMap_map (f : P' ⟶ P) (x : (affineSheaf p Q).obj.obj (op P)) :
    pointMap ((affineSheaf p Q).obj.map f.op x) = f ≫ pointMap x :=
  congrArg ULift.down (ConcreteCategory.congr_hom ((inv (unit Q)).naturality f.op) x)

private theorem map_affinePoint (f : P' ⟶ P) (g : P ⟶ Q) :
    (affineSheaf p Q).obj.map f.op (affinePoint p g) = affinePoint p (f ≫ g) := by
  let y : (yoneda.obj Q ⋙ liftTypes).obj (op P) := ULift.up g
  have h := ConcreteCategory.congr_hom ((unit Q).naturality f.op) y
  exact h.symm

private theorem affineMap_affinePoint (f : P' ⟶ P) (g : P ⟶ Q) :
    (affineMap p g).hom.app (op P') (affinePoint p f) = affinePoint p (f ≫ g) :=
  (congrFun (congrArg (fun a ↦ a.app (op P')) (toSheafify_naturality
    (AffinePerfectoidVSite.topology p) (Functor.whiskerRight (yoneda.map g) liftTypes)))
      (ULift.up f)).symm

-- Every map between the sheaves of two affinoid perfectoids comes from a morphism.
private theorem exists_affineMap_eq (a : affineSheaf p P ⟶ affineSheaf p Q) :
    ∃ g : P ⟶ Q, affineMap p g = a := by
  refine ⟨pointMap (a.hom.app (op P) (affinePoint p (𝟙 P))), Sheaf.hom_ext ?_⟩
  refine sheafify_hom_ext _ _ _ (affineSheaf p Q).property ?_
  ext T f
  obtain ⟨f⟩ := f
  change (affineMap p _).hom.app T (affinePoint p f) = a.hom.app T (affinePoint p f)
  rw [affineMap_affinePoint, ← map_affinePoint, affinePoint_pointMap]
  refine (ConcreteCategory.congr_hom (a.hom.naturality f.op) (affinePoint p (𝟙 P))).symm.trans ?_
  exact congrArg _ ((map_affinePoint f (𝟙 P)).trans (congrArg _ (Category.comp_id f)))

private theorem affineMap_id (Q : Affine p) : affineMap p (𝟙 Q) = 𝟙 (affineSheaf p Q) := by
  have h : Functor.whiskerRight (yoneda.map (𝟙 Q)) liftTypes = 𝟙 (yoneda.obj Q ⋙ liftTypes) := by
    rw [yoneda.map_id]
    exact Functor.whiskerRight_id' _
  exact (congrArg (presheafToSheaf _ _).map h).trans ((presheafToSheaf _ _).map_id _)

private theorem isOpenChart_id (P : Affine p) : IsOpenChart p (𝟙 (affineSheaf p P)) := by
  refine ⟨inferInstance, fun Q a ↦ ?_⟩
  obtain ⟨g, hg⟩ := exists_affineMap_eq a
  have hid : affineMap p (RationalModel.self Q).map = 𝟙 (affineSheaf p Q) := affineMap_id Q
  have h : affineMap p g ≫ 𝟙 _ = affineMap p (RationalModel.self Q).map ≫ a :=
    (Category.comp_id _).trans
      (hg.trans ((congrArg (· ≫ a) hid).trans (Category.id_comp a)).symm)
  refine ⟨PUnit, fun _ ↦ RationalModel.self Q, fun _ ↦ g, fun _ ↦ h, fun G b c hbc ↦ ?_⟩
  have hsnd : chartLift p (𝟙 _) a (RationalModel.self Q) g h ≫ pullback.snd _ _ = 𝟙 _ :=
    (pullback.lift_snd _ _ _).trans hid
  have hiso : IsIso (chartLift p (𝟙 _) a (RationalModel.self Q) g h) :=
    IsIso.of_isIso_fac_right hsnd
  exact (cancel_epi _).1 (hbc ⟨⟩)

-- The sheaf of an affinoid perfectoid, with the identity as its only chart.
private def affineSpace (P : Affine p) : PerfectoidSpace p where
  sheaf := affineSheaf p P
  atlas :=
    { index := PUnit
      affine := fun _ ↦ P
      chart := fun _ ↦ 𝟙 _
      open_chart := fun _ ↦ isOpenChart_id P
      covers := fun _ a b h ↦ by simpa using h ⟨⟩ }

end Points

variable {E : MixedField p} (C : CoefficientData p E)

/-- The affine space is the original sheafified representable with its actual residue scalars. -/
@[no_expose] def affineRelativeBase (S : Base p C) :
    MathlibExt.AlgebraicGeometry.RelativePerfectoidBases.AffineModel p C S where
  space :=
    { perfectoid := affineSpace S.pair
      small_atlas := inferInstanceAs (Small.{0} PUnit.{2})
      coefficients := fun _ x ↦
        (plusMap p (pointMap x)).comp (algebraMap (Residue p E) S.pair.plus)
      natural := fun f x ↦ by
        change (plusMap p (pointMap ((affineSheaf p S.pair).obj.map f.op x))).comp _ = _
        rw [pointMap_map]
        rfl }
  comparison := Iso.refl _
  normalized P f := by
    change (plusMap p (pointMap (affinePoint p f))).comp _ = _
    rw [pointMap_affinePoint]

end WantedExt.AlgebraicGeometry.RelativeFFCurves
