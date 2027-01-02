/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.AlgebraicGeometry.RootStacks

/-!
# Tensor powers of a framed line

The power of the unit section gives a basis of its tensor power. In that basis, a scalar
section has tensor power equal to its ordinary power.
-/

@[expose] public noncomputable section

namespace AlgebraicGeometry.RootStackArtin
namespace FramedObjects

open CategoryTheory CategoryTheory.MonoidalCategory _root_.AlgebraicGeometry
open MathlibExt.AlgebraicGeometry.CoherentCurveLinearSeries
open MathlibExt.AlgebraicGeometry.RootStacks MathlibExt.AlgebraicGeometry.LineBundleTaskContracts

universe u

variable (X : Scheme.{u})

/-- The power of the unit section gives the canonical trivialization of its tensor power. -/
lemma isIso_powerId (n : ℕ) : IsIso (sectionPower (𝟙 (structureModule X)) n) := by
  induction n with
  | zero => exact inferInstanceAs (IsIso (𝟙 (structureModule X)))
  | succ n ih =>
    change IsIso (unitDiagonal X ≫ tensorMap (sectionPower (𝟙 (structureModule X)) n) _)
    let adj := PresheafOfModules.sheafificationAdjunction (𝟙 X.ringCatSheaf.obj)
    let i := (asIso (adj.counit.app (structureModule X))).symm ≪≫
      (sheafifyModules X).mapIso (λ_ ((forgetModules X).obj (structureModule X))).symm
    let j := (forgetModules X).mapIso (asIso (sectionPower (𝟙 (structureModule X)) n))
    let k := (forgetModules X).mapIso (Iso.refl (structureModule X))
    rw [tensorMap_eq]
    exact (i ≪≫ (sheafifyModules X).mapIso (tensorIso j k)).isIso_hom

/-- Endomorphisms of a monoidal unit act by multiplication on its tensor square. -/
private lemma unitTensor {C : Type*} [Category C] [MonoidalCategory C]
    (a b : 𝟙_ C ⟶ 𝟙_ C) : (λ_ (𝟙_ C)).inv ≫ (a ⊗ₘ b) = (a ≫ b) ≫ (λ_ (𝟙_ C)).inv := by
  rw [tensorHom_def, ← Category.assoc, unitors_inv_equal, ← rightUnitor_inv_naturality,
    Category.assoc, ← unitors_inv_equal, ← leftUnitor_inv_naturality, Category.assoc]

/-- The unit section diagonal intertwines the actual sheafified tensor with composition. -/
lemma diagonal_comp_tensor (a b : structureModule X ⟶ structureModule X) :
    unitDiagonal X ≫ tensorMap a b = (a ≫ b) ≫ unitDiagonal X := by
  let F := forgetModules X
  let G := sheafifyModules X
  let adj := PresheafOfModules.sheafificationAdjunction (𝟙 X.ringCatSheaf.obj)
  let O := structureModule X
  let nativeIso := asIso (adj.counit.app (structureModule X))
  let i : G.obj (F.obj O) ≅ O := nativeIso
  let d : F.obj O ⟶ F.obj O ⊗ F.obj O := (λ_ (𝟙_ (ModulePresheaves X))).inv
  have hd : d ≫ (F.map a ⊗ₘ F.map b) = F.map (a ≫ b) ≫ d := by
    rw [F.map_comp]
    exact unitTensor (C := ModulePresheaves X) (F.map a) (F.map b)
  have h : G.map (F.map (a ≫ b)) ≫ i.hom = i.hom ≫ (a ≫ b) := adj.counit_naturality _
  have hi : i.inv ≫ G.map (F.map (a ≫ b)) = (a ≫ b) ≫ i.inv := by
    apply i.eq_comp_inv.mpr
    rw [Category.assoc, h, Iso.inv_hom_id_assoc]
  rw [tensorMap_eq]
  change (i.inv ≫ G.map d) ≫ G.map (F.map a ⊗ₘ F.map b) = (a ≫ b) ≫ i.inv ≫ G.map d
  calc
    _ = i.inv ≫ G.map (d ≫ (F.map a ⊗ₘ F.map b)) := by rw [G.map_comp, Category.assoc i.inv]
    _ = (i.inv ≫ G.map (F.map (a ≫ b))) ≫ G.map d := by rw [hd, G.map_comp, Category.assoc i.inv]
    _ = _ := by rw [hi, Category.assoc (a ≫ b)]

/-- On a framed line the tensor power of a scalar is its ordinary power. -/
lemma sectionPower_scalar (e : End (structureModule X)) (n : ℕ) :
    sectionPower e.asHom n = (e ^ n).asHom ≫ sectionPower (𝟙 (structureModule X)) n := by
  induction n with
  | zero => exact (Category.id_comp _).symm
  | succ n ih =>
    let q := sectionPower (𝟙 (structureModule X)) n
    change unitDiagonal X ≫ tensorMap (sectionPower e.asHom n) e.asHom =
      (e ^ (n + 1)).asHom ≫ unitDiagonal X ≫ tensorMap q (𝟙 _)
    rw [ih, ← Category.comp_id e.asHom, tensorMap_comp, ← Category.assoc,
      diagonal_comp_tensor, Category.assoc, pow_succ', End.mul_asHom]

/-- A chart with a root coordinate and a frame of the prescribed line gives an actual
object of the root groupoid (not a construction of a root stack). -/
def framedObject {L : X.Modules} (s : Section L) (n : ℕ) (q : End (structureModule X))
    (frame : structureModule X ≅ L) (hq : (q ^ n).asHom ≫ frame.hom = s) : RootObject L s n := by
  have hp := isIso_powerId X n
  exact {
    module := structureModule X
    line := isLineBundle_structureModule X
    rootSection := q.asHom
    powerIso := (asIso (sectionPower (𝟙 (structureModule X)) n)).symm ≪≫ frame
    section_eq := by
      rw [sectionPower_scalar, Iso.trans_hom, Iso.symm_hom, Category.assoc]
      simpa using hq }

end FramedObjects
end AlgebraicGeometry.RootStackArtin
