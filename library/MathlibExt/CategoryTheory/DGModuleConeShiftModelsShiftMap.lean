/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.CategoryTheory.DGModuleConeShiftModels

/-!
# The shift of a map of right DG modules

For a map `f : M ⟶ N` of right DG modules and shift models `SM` of `M` and `SN` of `N` by `n`,
the shifted map is, at every object, the shift by `n` of the component of `f`, transported along
the two value isomorphisms. These components are natural because the actions of both shift
models carry the same sign `(-1)^(n p)` and `f` is a closed map of degree zero.
-/

open CategoryTheory Opposite
open CochainComplex.HomComplex
open MathlibExt.DGSource
open MathlibExt.CategoryTheory.DGModelContracts
open MathlibExt.CategoryTheory.DGQuasiFunctorModels
open MathlibExt.CategoryTheory.DGModuleConeShiftModels

universe u

variable {k : Type u} [CommRing k] {C : DGCat k} {M N : RightModule k C} {n : ℤ}

/-- The component at `x`: the shifted component of `f`, between the two shift models. -/
private noncomputable def shiftMapComponent (f : M ⟶ N) (SM : ModuleShiftModel M n)
    (SN : ModuleShiftModel N n) (x : Cᵒᵖ) :
    SM.module.toEnrichedFunctor.obj x ⟶ SN.module.toEnrichedFunctor.obj x :=
  (SM.valueIso x).hom ≫ (moduleComponent f x)⟦n⟧' ≫ (SN.valueIso x).inv

private theorem moduleComponent_f (f : M ⟶ N) (x : Cᵒᵖ) (i : ℤ) :
    (moduleComponent f x).f i = (f.dgApp x : Cochain _ _ 0).v i i (add_zero i) := rfl

/-- The shifted action commutes with the shifted components of a closed degree-zero map. -/
private theorem shiftAction_comm (f : M ⟶ N) (x y : Cᵒᵖ) (p r : ℤ) (g : DGHom k p x y) :
    shiftActionDegree M n x y p r g ≫ ((moduleComponent f y)⟦n⟧').f (r + p) =
      ((moduleComponent f x)⟦n⟧').f r ≫ shiftActionDegree N n x y p r g := by
  have hf := f.dgComp_dgMap_dgApp g
  rw [dgComp_linearHomComplex, dgComp_linearHomComplex] at hf
  simp only [mul_zero, zero_mul, Int.negOnePow_zero, one_smul] at hf
  have hv := congrArg (fun z : Cochain _ _ p => z.v (r + n) (r + p + n) (by omega)) hf
  rw [Cochain.comp_v _ _ _ (r + n) (r + p + n) (r + p + n) (by omega) (by omega),
    Cochain.comp_v _ _ _ (r + n) (r + n) (r + p + n) (by omega) (by omega)] at hv
  rw [CochainComplex.shiftFunctor_map_f', CochainComplex.shiftFunctor_map_f', shiftActionDegree,
    shiftActionDegree]
  simp only [CochainComplex.shiftFunctorObjXIso, HomologicalComplex.XIsoOfEq_rfl, Iso.refl_hom,
    Iso.refl_inv, Category.comp_id, Linear.units_smul_comp, Linear.comp_units_smul,
    moduleComponent_f]
  erw [Category.id_comp, Category.id_comp]
  rw [hv]

/-- The inverse value isomorphism of a shift model intertwines its action with the shifted
action. -/
private theorem valueIso_inv_action {P : RightModule k C} (S : ModuleShiftModel P n)
    (x y : Cᵒᵖ) (p r : ℤ) (g : DGHom k p x y) :
    (S.valueIso x).inv.f r ≫
        (S.module.toEnrichedFunctor.dgMap p g : Cochain _ _ p).v r (r + p) rfl =
      shiftActionDegree P n x y p r g ≫ (S.valueIso y).inv.f (r + p) := by
  rw [← cancel_mono ((S.valueIso y).hom.f (r + p)), Category.assoc, S.action_eq x y p r g,
    Category.assoc, ← HomologicalComplex.comp_f, Iso.inv_hom_id, HomologicalComplex.id_f,
    Category.comp_id, ← Category.assoc, ← HomologicalComplex.comp_f, Iso.inv_hom_id,
    HomologicalComplex.id_f, Category.id_comp]

private theorem shiftMapComponent_naturality (f : M ⟶ N) (SM : ModuleShiftModel M n)
    (SN : ModuleShiftModel N n) {x y : Cᵒᵖ} (p : ℤ) (g : DGHom k p x y) :
    dgComp k (SM.module.toEnrichedFunctor.dgMap p g)
        (Cochain.ofHom (shiftMapComponent f SM SN y) : DGHom k 0 _ _) (add_zero p) =
      dgComp k (Cochain.ofHom (shiftMapComponent f SM SN x) : DGHom k 0 _ _)
        (SN.module.toEnrichedFunctor.dgMap p g) (zero_add p) := by
  rw [dgComp_linearHomComplex, dgComp_linearHomComplex]
  simp only [mul_zero, zero_mul, Int.negOnePow_zero, one_smul]
  refine Cochain.ext _ _ (fun r q hrq => ?_)
  have hq : q = r + p := by omega
  subst hq
  rw [Cochain.comp_v _ _ _ r (r + p) (r + p) rfl (add_zero _),
    Cochain.comp_v _ _ _ r r (r + p) (add_zero r) rfl, Cochain.ofHom_v, Cochain.ofHom_v]
  simp only [shiftMapComponent, HomologicalComplex.comp_f, Category.assoc]
  rw [← Category.assoc, SM.action_eq x y p r g, Category.assoc, reassoc_of% shiftAction_comm,
    valueIso_inv_action]

/-- The shifted map, as a DG natural transformation. -/
private noncomputable def shiftMap (f : M ⟶ N) (SM : ModuleShiftModel M n)
    (SN : ModuleShiftModel N n) : SM.module ⟶ SN.module :=
  DGNatTrans.ofDGApp (fun x ↦ (Cochain.ofHom (shiftMapComponent f SM SN x) : DGHom k 0 _ _))
    (fun x ↦ by
      rw [mem_dgCycles, dgDifferential_linearHomComplex]
      exact δ_ofHom _)
    (fun p g ↦ shiftMapComponent_naturality f SM SN p g)

private theorem moduleComponent_shiftMap (f : M ⟶ N) (SM : ModuleShiftModel M n)
    (SN : ModuleShiftModel N n) (x : Cᵒᵖ) :
    moduleComponent (shiftMap f SM SN) x = shiftMapComponent f SM SN x := by
  ext1 i
  change ((shiftMap f SM SN).dgApp x : Cochain _ _ 0).v i i _ = _
  rw [shiftMap, DGNatTrans.dgApp_ofDGApp]
  exact Cochain.ofHom_v _ i

namespace WantedExt.AlgebraicGeometry.DGInductionDiagramFoundationsWanted

/-- The actual shifted module morphism is normalized at every point. -/
@[nolint defsWithUnderscore]
public noncomputable def dg_diagram_module_shift_map (k : Type u) [Field k] (C : DGCat k)
    (M N : RightModule k C) (f : M ⟶ N) (n : ℤ)
    (SM : ModuleShiftModel M n) (SN : ModuleShiftModel N n) : ModuleShiftMapModel f n SM SN where
  map := shiftMap f SM SN
  normalized x := by
    rw [moduleComponent_shiftMap, shiftMapComponent, Category.assoc, Category.assoc,
      Iso.inv_hom_id, Category.comp_id]

end WantedExt.AlgebraicGeometry.DGInductionDiagramFoundationsWanted
