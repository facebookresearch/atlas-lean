/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.CategoryTheory.Sites.Pullback
public import Mathlib.CategoryTheory.Sites.PreservesSheafification
public import Mathlib.CategoryTheory.Functor.KanExtension.Preserves

/-!
# Inverse image and a functor to types

Compare the two inverse images using their left Kan extensions followed by sheafification.
Preservation of those Kan extensions and of sheafification identifies the carriers compatibly
with the chosen adjunction units.
-/

open CategoryTheory CategoryTheory.Limits Opposite Functor
@[expose] public noncomputable section
namespace SheafOfModules.InverseImage.ConcreteCarrier
variable {C D : Type 1} [Category.{0} C] [Category.{1} D]
  {J : GrothendieckTopology C} {K : GrothendieckTopology D} (F : C ⥤ D) [F.IsContinuous J K]

private abbrev model (A : Type*) [Category* A] [HasWeakSheafify K A]
    [∀ P : Cᵒᵖ ⥤ A, F.op.HasLeftKanExtension P] :=
  Functor.sheafPullbackConstruction.sheafPullback F A J K

private theorem modelUnit (A : Type*) [Category* A] [HasWeakSheafify K A]
    [∀ P : Cᵒᵖ ⥤ A, F.op.HasLeftKanExtension P] (S : Sheaf J A) :
    ((Functor.sheafPullbackConstruction.sheafAdjunctionContinuous F A J K).unit.app S).hom =
      F.op.leftKanExtensionUnit S.obj ≫ whiskerLeft F.op (toSheafify K
          (F.op.leftKanExtension S.obj)) := by
  change (sheafToPresheaf J A).map
    ((Functor.sheafPullbackConstruction.sheafAdjunctionContinuous F A J K).unit.app S) =
    F.op.leftKanExtensionUnit S.obj ≫ whiskerLeft F.op (toSheafify K (F.op.leftKanExtension S.obj))
  let a := (F.op.lanAdjunction A).comp (sheafificationAdjunction K A)
  have h := a.map_restrictFullyFaithful_unit_app
    (L := model (J := J) (K := K) F A) (R := F.sheafPushforwardContinuous A J K)
    (fullyFaithfulSheafToPresheaf J A) (Functor.FullyFaithful.id (Sheaf K A))
    (Iso.refl _) (Iso.refl _) S
  refine h.trans ?_
  simp only [Iso.refl_hom, NatTrans.id_app]
  erw [(sheafToPresheaf K A ⋙ (whiskeringLeft Cᵒᵖ Dᵒᵖ A).obj F.op).map_id,
    Category.id_comp, Category.comp_id]
  dsimp only [a]
  erw [Adjunction.comp_unit_app, Functor.lanAdjunction_unit]
  rfl

private abbrev ma (A : Type*) [Category* A] [HasWeakSheafify K A]
    [∀ P : Cᵒᵖ ⥤ A, F.op.HasLeftKanExtension P] :=
  Functor.sheafPullbackConstruction.sheafAdjunctionContinuous F A J K

private theorem sheafTypes_ext {Z : Type*} [Category* Z] {T : GrothendieckTopology Z}
    {X Y : Sheaf T (Type 1)} (a b : X ⟶ Y)
    (h : ∀ V (x : X.obj.obj V), a.hom.app V x = b.hom.app V x) : a = b :=
  ObjectProperty.hom_ext _ (NatTrans.ext (funext fun V => ConcreteCategory.hom_ext _ _ (h V)))

private theorem mateIso {A : Sheaf J (Type 1)} {B : Sheaf K (Type 1)}
    (u : A ⟶ (F.sheafPushforwardContinuous (Type 1) J K).obj B)
    (e : (F.sheafPullback (Type 1) J K).obj A ≅ B)
    (h : ∀ U (x : A.obj.obj U), e.hom.hom.app (F.op.obj U)
      (((F.sheafAdjunctionContinuous (Type 1) J K).unit.app A).hom.app U x) = u.hom.app U x) :
    IsIso (((F.sheafAdjunctionContinuous (Type 1) J K).homEquiv A B).symm u) := by
  let adj := F.sheafAdjunctionContinuous (Type 1) J K
  have he := (adj.homEquiv_unit A B e.hom).trans (sheafTypes_ext _ _ h)
  rw [← he, Equiv.symm_apply_apply]
  infer_instance

variable {E : Type 2} [Category.{1} E] (H : E ⥤ Type 1)
  [HasWeakSheafify K E] [J.HasSheafCompose H] [K.HasSheafCompose H] [K.PreservesSheafification H]
  [∀ P : Cᵒᵖ ⥤ E, F.op.HasLeftKanExtension P] [H.PreservesLeftKanExtensions F.op]

private def modelIso (S : Sheaf J E) :
    (model (J := J) (K := K) F (Type 1)).obj ((sheafCompose J H).obj S) ≅
      (sheafCompose K H).obj ((model (J := J) (K := K) F E).obj S) :=
  (presheafToSheaf K (Type 1)).mapIso
      (H.leftKanExtensionCompIsoOfPreserves S.obj F.op).symm ≪≫
    (sheafComposeNatIso K H (sheafificationAdjunction K E)
      (sheafificationAdjunction K (Type 1))).app (F.op.leftKanExtension S.obj)

private def iso (S : Sheaf J E) :
    (F.sheafPullback (Type 1) J K).obj ((sheafCompose J H).obj S) ≅
      (sheafCompose K H).obj ((F.sheafPullback E J K).obj S) :=
  (Functor.sheafPullbackConstruction.sheafPullbackIso F (Type 1) J K).app _ ≪≫ modelIso F H S ≪≫
    (sheafCompose K H).mapIso ((Functor.sheafPullbackConstruction.sheafPullbackIso F E J K).app
        S).symm

private theorem model_normal (S : Sheaf J E) (U : Cᵒᵖ) (x : H.obj (S.obj.obj U)) :
    ((modelIso F H S).hom.hom.app (F.op.obj U))
      ((((ma (J := J) (K := K) F (Type 1)).unit.app ((sheafCompose J H).obj S)).hom.app U) x) =
      (H.map (((ma (J := J) (K := K) F E).unit.app S).hom.app U)) x := by
  let O := F.op.leftKanExtension S.obj
  let V := F.op.obj U
  let G := H
  let k := G.leftKanExtensionCompIsoOfPreserves S.obj F.op
  let z := ((F.op.leftKanExtensionUnit (S.obj ⋙ G)).app U) x
  let a := (H.map ((F.op.leftKanExtensionUnit S.obj).app U)) x
  have h₁ : k.inv.app V z = a := ConcreteCategory.congr_hom
    (Functor.leftKanExtensionCompIsoOfPreserves_inv_fac_app G S.obj F.op U) x
  have h₂ := ConcreteCategory.congr_hom (NatTrans.congr_app (toSheafify_naturality K k.inv) V) z
  have h₃ := ConcreteCategory.congr_hom (NatTrans.congr_app (sheafComposeIso_hom_fac K G O) V)
      (k.inv.app V z)
  dsimp only [ma]
  rw [modelUnit F (Type 1) ((sheafCompose J H).obj S), modelUnit F E S]
  exact (congrArg ((sheafifyComposeIso K G O).hom.app V) h₂.symm).trans
    ((h₃.trans (congrArg (fun y => (H.map ((toSheafify K O).app V)) y) h₁)).trans
      (ConcreteCategory.congr_hom (H.map_comp ((F.op.leftKanExtensionUnit S.obj).app U)
        ((toSheafify K O).app V)) x).symm)

/-- The map of type sheaves obtained by forgetting structure on the inverse-image unit. -/
def typeUnit (S : Sheaf J E) : (sheafCompose J H).obj S ⟶
    (F.sheafPushforwardContinuous (Type 1) J K).obj
      ((sheafCompose K H).obj ((F.sheafPullback E J K).obj S)) :=
  (sheafCompose J H).map ((F.sheafAdjunctionContinuous E J K).unit.app S)

private theorem native_normal (S : Sheaf J E) (U : Cᵒᵖ) (x : H.obj (S.obj.obj U)) :
    ((iso F H S).hom.hom.app (F.op.obj U))
      ((((F.sheafAdjunctionContinuous (Type 1) J K).unit.app
          ((sheafCompose J H).obj S)).hom.app U) x) =
      ((typeUnit F H S).hom.app U) x := by
  let V := F.op.obj U
  let S' := (sheafCompose J H).obj S
  let T := F.sheafAdjunctionContinuous (Type 1) J K
  let R := F.sheafAdjunctionContinuous E J K
  let mt := ma (J := J) (K := K) F (Type 1)
  let mr := ma (J := J) (K := K) F E
  let r := (R.leftAdjointUniq mr).app S
  let t := (T.leftAdjointUniq mt).app S'
  have ht := congrArg (fun k : S' ⟶ _ => k.hom.app U x) (T.unit_leftAdjointUniq_hom_app mt S')
  have hr := congrArg (fun k : S ⟶ _ => (H.map (k.hom.app U)) x)
      (R.unit_leftAdjointUniq_hom_app mr S)
  let R' := (F.sheafPullback E J K).obj S
  have cmap : H.map (r.hom.hom.app V) ≫ H.map (r.inv.hom.app V) = 𝟙 _ := by
    rw [← H.map_comp]
    exact (congrArg H.map (congrArg (fun k : R' ⟶ R' => k.hom.app V) r.hom_inv_id)).trans
        (H.map_id _)
  have hr' : (H.map (r.hom.hom.app V)) ((H.map ((R.unit.app S).hom.app U)) x) =
      (H.map ((mr.unit.app S).hom.app U)) x := by
    exact (ConcreteCategory.congr_hom (H.map_comp ((R.unit.app S).hom.app U)
        (r.hom.hom.app V)) x).symm.trans hr
  exact (congrArg (fun y => (H.map (r.inv.hom.app V)) ((modelIso F H S).hom.hom.app V y)) ht).trans
    ((congrArg (H.map (r.inv.hom.app V)) ((model_normal F H S U x).trans hr'.symm)).trans
        (ConcreteCategory.congr_hom cmap _))

/-- The transpose of the underlying unit is an isomorphism of type sheaves. -/
theorem typeUnit_isIso (S : Sheaf J E) :
    IsIso (((F.sheafAdjunctionContinuous (Type 1) J K).homEquiv _ _).symm (typeUnit F H S)) :=
  mateIso F (A := (sheafCompose J H).obj S) (B := (sheafCompose K H).obj
      ((F.sheafPullback E J K).obj S))
    (typeUnit F H S) (iso F H S) (native_normal F H S)

end SheafOfModules.InverseImage.ConcreteCarrier
