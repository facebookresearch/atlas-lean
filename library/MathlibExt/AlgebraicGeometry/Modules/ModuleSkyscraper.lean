/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.AlgebraicGeometry.Modules.ModuleStalk
public import Mathlib.Topology.Sheaves.SheafCondition.UniqueGluing

/-!
# Skyscrapers of modules

For a sheaf of commutative rings on a space, taking the module stalk
at a point is left adjoint to forming the skyscraper with coefficients
in a module over the stalk ring. The action on sections uses the
germ map at that point.
-/

@[expose] public noncomputable section

namespace SheafOfModules

open CategoryTheory Limits TopologicalSpace Opposite TopCat.Presheaf

universe u

variable {X : TopCat.{u}} (R : X.Sheaf CommRingCat.{u}) (x : X)

variable (W : ModuleCat.{u} ↑(stalk R.obj x))

/-- The additive skyscraper with sections written as functions from a
membership proof, so the restriction maps act by precomposition. -/
def skySections : X.Presheaf Ab.{u} where
  obj U := AddCommGrpCat.of (PLift (x ∈ U.unop) → W)
  map i := AddCommGrpCat.ofHom
    { toFun := fun s h => s ⟨i.unop.le h.down⟩
      map_zero' := rfl
      map_add' := fun _ _ => rfl }
  map_id _ := rfl
  map_comp _ _ := rfl

/-- The membership presentation of the skyscraper satisfies unique
gluing. On a cover containing `x`, choose the value from any member
containing `x`. -/
theorem skySections_isSheaf : (skySections R x W).IsSheaf := by
  rw [isSheaf_iff_isSheafUniqueGluing]
  intro ι U s hs
  let i (h : x ∈ iSup U) := (Opens.mem_iSup.mp h).choose
  have hi (h : x ∈ iSup U) : x ∈ U (i h) := (Opens.mem_iSup.mp h).choose_spec
  refine ⟨fun h => s (i h.down) ⟨hi h.down⟩, ?_, ?_⟩
  · intro j
    funext h
    let hy := (Opens.leSupr U j).le h.down
    exact congrFun (hs (i hy) j) ⟨hi hy, h.down⟩
  · intro t ht
    funext h
    exact congrFun (ht (i h.down)) ⟨hi h.down⟩

/-- The skyscraper module sheaf with sections acted on through the germ
map at `x` on every open containing `x`. -/
def moduleSky :
    SheafOfModules.{u} ((sheafCompose _ (forget₂ CommRingCat RingCat.{u})).obj R) :=
  let action (U : (Opens X)ᵒᵖ) (h : PLift (x ∈ U.unop)) :
      Module (R.obj.obj U) W :=
    Module.compHom W (germ R.obj U.unop x h.down).hom
  let sectionModule (U : (Opens X)ᵒᵖ) : Module (R.obj.obj U) ((skySections R x W).obj U) :=
    @Pi.module _ (fun _ => W) _ _ _ (action U)
  { val := @PresheafOfModules.ofPresheaf _ _ _ (skySections R x W) sectionModule
      (fun {U V} i r m => by
      funext h
      exact congrArg (fun a : ↑(stalk R.obj x) => a • m ⟨i.unop.le h.down⟩)
        (germ_res_apply' R.obj i x h.down r).symm)
    isSheaf := skySections_isSheaf R x W }

/-- The functor sending a module over the stalk ring to its skyscraper. -/
def skyFunctor : ModuleCat.{u} ↑(stalk R.obj x) ⥤
    SheafOfModules.{u} ((sheafCompose _ (forget₂ CommRingCat RingCat.{u})).obj R) where
  obj := moduleSky R x
  map {V W} f := ⟨{
    app U := ModuleCat.ofHom
      (X := (moduleSky R x V).val.obj U) (Y := (moduleSky R x W).val.obj U)
      { toFun := fun s (h : PLift (x ∈ U.unop)) => f (s h)
        map_add' := fun s t => funext fun h => map_add f.hom (s h) (t h)
        map_smul' := fun a s => funext fun h =>
          f.hom.map_smul (germ R.obj U.unop x h.down a) (s h) }
    naturality := fun _ => rfl }⟩
  map_id _ := rfl
  map_comp _ _ := rfl

/-- Germs assemble into a natural map to the skyscraper of the stalk. -/
def moduleSkyUnit : 𝟭 _ ⟶ moduleStalk R x ⋙ skyFunctor R x where
  app M := ⟨{
    app U := ModuleCat.ofHom
      (X := M.val.obj U) (Y := (moduleSky R x ((moduleStalk R x).obj M)).val.obj U)
      { toFun := fun s (h : PLift (x ∈ U.unop)) => germ M.val.presheaf U.unop x h.down s
        map_add' := fun s t => funext fun h =>
          map_add (germ M.val.presheaf U.unop x h.down).hom s t
        map_smul' := fun a s => funext fun h =>
          PresheafOfModules.germ_smul M.val x U.unop h.down a s }
    naturality := fun {U V} i => by
      ext s
      funext h
      exact germ_res_apply' M.val.presheaf i x h.down s }⟩
  naturality M N f := by
    ext U s
    funext h
    exact (moduleStalk_map_germ R x f U.unop h.down s).symm

/-- The evaluations on open neighborhoods of the point form a cocone on
the stalk diagram of the additive skyscraper. -/
def skyCocone : Cocone ((OpenNhds.inclusion x).op ⋙ (moduleSky R x W).val.presheaf) where
  pt := AddCommGrpCat.of W
  ι :=
    { app := fun U => AddCommGrpCat.ofHom
        { toFun := fun s => s ⟨U.unop.2⟩
          map_add' := fun _ _ => rfl
          map_zero' := rfl }
      naturality := fun _ _ _ => rfl }

/-- Evaluation at the supporting point descends to the stalk, by
`colimit.desc`. -/
def skyEval : (moduleStalk R x).obj (moduleSky R x W) ⟶ W :=
  let g : ↑(stalk (moduleSky R x W).val.presheaf x) →+ W :=
    (colimit.desc _ (skyCocone R x W)).hom
  ModuleCat.ofHom (X := (moduleStalk R x).obj (moduleSky R x W)) (Y := W)
    { g with
      map_smul' := linear_on_germs R x (M := moduleSky R x W) g fun U hx a s => by
        have he (m : (moduleSky R x W).val.obj (op U)) :
            g (germ (moduleSky R x W).val.presheaf U x hx m) = m ⟨hx⟩ :=
          ConcreteCategory.congr_hom (colimit.ι_desc (skyCocone R x W) (op ⟨U, hx⟩)) m
        rw [he, he]
        rfl }

/-- Evaluation of the germ of a section of the skyscraper returns its
value at the point, by `colimit.ι_desc`. -/
lemma skyEval_germ (U : Opens X) (hx : x ∈ U) (m : PLift (x ∈ U) → W) :
    skyEval R x W (germ (moduleSky R x W).val.presheaf U x hx m) = m ⟨hx⟩ :=
  ConcreteCategory.congr_hom (colimit.ι_desc (skyCocone R x W) (op ⟨U, hx⟩)) m

/-- Taking module stalks is left adjoint to the module skyscraper functor. -/
def moduleStalkAdjunction : moduleStalk R x ⊣ skyFunctor R x where
  unit := moduleSkyUnit R x
  counit :=
    { app := skyEval R x
      naturality := fun V W f => by
        ext t
        obtain ⟨U, hx, m, rfl⟩ := exists_germ_eq (moduleSky R x V).val.presheaf t
        change skyEval R x W ((moduleStalk R x).map ((skyFunctor R x).map f) _) =
          f (skyEval R x V _)
        erw [moduleStalk_map_germ, skyEval_germ, skyEval_germ]
        rfl }
  left_triangle_components M := by
    ext t
    obtain ⟨U, hx, m, rfl⟩ := exists_germ_eq M.val.presheaf t
    change skyEval R x _ ((moduleStalk R x).map ((moduleSkyUnit R x).app M) _) = _
    erw [moduleStalk_map_germ, skyEval_germ]
    rfl
  right_triangle_components W := by
    ext U m
    funext h
    exact skyEval_germ R x W U.unop h.down m

/-- For a sheaf of commutative rings `R` on `X`, taking the stalk of an `R`-module at `x`
is left adjoint to the skyscraper functor from modules over the stalk ring at `x`. -/
instance moduleStalk_isLeftAdjoint : (moduleStalk R x).IsLeftAdjoint :=
  (moduleStalkAdjunction R x).isLeftAdjoint

end SheafOfModules
