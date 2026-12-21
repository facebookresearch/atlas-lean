/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.CategoryTheory.DGModuleConeShiftModels
public import Mathlib.Algebra.Homology.HomotopyCategory.HomComplexShift

/-!
# The module map of a closed homogeneous map into the shifted module

A closed degree-`n` map `a : M ⟶ N` of right DG modules gives a closed degree-zero map from `M`
to any shift model `S` of `N` by `n`: at each point it is the component of `a`, shifted into
`N⟦n⟧` and transported by the shift model's value isomorphism. These components are natural
because the shift model's action carries the sign `(-1)^(n p)` that the degree-`n` naturality of
`a` produces.
-/

open CategoryTheory Opposite
open CochainComplex.HomComplex
open MathlibExt.DGSource
open MathlibExt.CategoryTheory.DGModelContracts
open MathlibExt.CategoryTheory.DGQuasiFunctorModels
open MathlibExt.CategoryTheory.DGModuleConeShiftModels

universe u

variable {k : Type u} [CommRing k] {C : DGCat k} {M N : RightModule k C} {n : ℤ}

/-- The component at `x`: the component of `a`, shifted into `N⟦n⟧`, then transported to the
shift model by its value isomorphism. -/
private noncomputable def shiftedComponent (a : DGHom k n M N) (S : ModuleShiftModel N n)
    (x : Cᵒᵖ) : DGHom k 0 (M.toEnrichedFunctor.obj x) (S.module.toEnrichedFunctor.obj x) :=
  (((DGFunctor.dgApp k n x a : Cochain _ _ n).rightShift n 0 (zero_add n)).comp
    (Cochain.ofHom (S.valueIso x).inv) (add_zero 0) : Cochain _ _ 0)

private theorem shiftedComponent_v (a : DGHom k n M N) (S : ModuleShiftModel N n) (x : Cᵒᵖ)
    (r : ℤ) :
    (shiftedComponent a S x : Cochain _ _ 0).v r r (add_zero r) =
      (DGFunctor.dgApp k n x a : Cochain _ _ n).v r (r + n) rfl ≫
        ((N.toEnrichedFunctor.obj x).shiftFunctorObjXIso n r (r + n) rfl).inv ≫
          (S.valueIso x).inv.f r := by
  unfold shiftedComponent
  rw [Cochain.comp_v _ _ (add_zero 0) r r r (add_zero r) (add_zero r),
    Cochain.rightShift_v _ n 0 (zero_add n) r r (add_zero r) (r + n) rfl, Cochain.ofHom_v,
    Category.assoc]

private theorem shiftedComponent_closed (a : DGHom k n M N) (h : dgDifferential k n a = 0)
    (S : ModuleShiftModel N n) (x : Cᵒᵖ) :
    δ 0 1 (shiftedComponent a S x : Cochain _ _ 0) = 0 := by
  have ha : δ n (n + 1) (DGFunctor.dgApp k n x a : Cochain _ _ n) = 0 := by
    rw [← dgDifferential_linearHomComplex, ← DGFunctor.dgApp_dgDifferential, h, map_zero]
  unfold shiftedComponent
  rw [δ_comp_ofHom, Cochain.δ_rightShift _ n 0 1 (zero_add n) (n + 1) (by omega), ha]
  simp

/-- The components are natural: the sign `(-1)^(p n)` of the degree-`n` naturality of `a`
cancels against the sign `(-1)^(n p)` of the shifted action. -/
private theorem shiftedComponent_natural (a : DGHom k n M N) (S : ModuleShiftModel N n) :
    DGFunctor.IsNatural (F := M) (G := S.module) (n := 0) (shiftedComponent a S) := by
  rw [DGFunctor.isNatural_iff]
  intro x y p f
  rw [dgComp_linearHomComplex, dgComp_linearHomComplex]
  simp only [mul_zero, zero_mul, Int.negOnePow_zero, one_smul]
  refine Cochain.ext _ _ (fun r q hrq => ?_)
  have hq : q = r + p := by omega
  subst hq
  rw [Cochain.comp_v _ _ _ r (r + p) (r + p) rfl (add_zero _),
    Cochain.comp_v _ _ _ r r (r + p) (add_zero r) rfl, shiftedComponent_v, shiftedComponent_v]
  have hS : (S.valueIso x).inv.f r ≫
      (S.module.toEnrichedFunctor.dgMap p f : Cochain _ _ p).v r (r + p) rfl =
      shiftActionDegree N n x y p r f ≫ (S.valueIso y).inv.f (r + p) := by
    rw [← cancel_mono ((S.valueIso y).hom.f (r + p)), Category.assoc, S.action_eq x y p r f,
      Category.assoc, ← HomologicalComplex.comp_f, Iso.inv_hom_id, HomologicalComplex.id_f,
      Category.comp_id, ← Category.assoc, ← HomologicalComplex.comp_f, Iso.inv_hom_id,
      HomologicalComplex.id_f, Category.id_comp]
  have ha := DGFunctor.dgComp_dgMap_dgApp k a f (rfl : p + n = p + n) (add_comm n p)
  rw [dgComp_linearHomComplex, dgComp_linearHomComplex, smul_smul, mul_comm n p,
    Int.units_mul_self, one_smul] at ha
  have hav := congrArg (fun z : Cochain _ _ (p + n) => z.v r (r + p + n) (by omega)) ha
  simp only [Cochain.units_smul_v] at hav
  rw [Cochain.comp_v _ _ _ r (r + p) (r + p + n) rfl rfl,
    Cochain.comp_v _ _ _ r (r + n) (r + p + n) rfl (by omega)] at hav
  have hav' := congrArg ((p * n).negOnePow • ·) hav
  simp only [smul_smul, Int.units_mul_self, one_smul] at hav'
  simp only [Category.assoc]
  rw [hS, shiftActionDegree, reassoc_of% hav', mul_comm n p]
  simp only [Linear.units_smul_comp, Linear.comp_units_smul, Category.assoc, Iso.inv_hom_id_assoc]

/-- The closed degree-zero map assembled from the components. -/
private noncomputable def shiftedCycle (a : DGHom k n M N) (S : ModuleShiftModel N n) :
    DGHom k 0 M S.module :=
  (DGFunctor.dgHomEquiv k M S.module 0).symm
    ⟨shiftedComponent a S, DGFunctor.mem_natTransSubmodule.mpr (shiftedComponent_natural a S)⟩

private theorem shiftedCycle_app (a : DGHom k n M N) (S : ModuleShiftModel N n) (x : Cᵒᵖ) :
    DGFunctor.dgApp k 0 x (shiftedCycle a S) = shiftedComponent a S x :=
  DGFunctor.dgApp_dgHomEquiv_symm_apply k _ x

private theorem shiftedCycle_mem (a : DGHom k n M N) (h : dgDifferential k n a = 0)
    (S : ModuleShiftModel N n) : shiftedCycle a S ∈ dgCycles k M S.module := by
  rw [mem_dgCycles]
  refine DGFunctor.dgHom_ext k fun x => ?_
  rw [DGFunctor.dgApp_dgDifferential, shiftedCycle_app, map_zero, dgDifferential_linearHomComplex]
  exact shiftedComponent_closed a h S x

/-- The degree-`r` component of the module map determined by a closed degree-zero map. -/
private theorem component_symm_f {P : RightModule k C} (η : dgCycles k M P) (x : Cᵒᵖ) (r : ℤ) :
    (moduleComponent ((DGFunctor.homEquivDGCycles k M P).symm η) x).f r =
      (DGFunctor.dgApp k 0 x η.1 : Cochain _ _ 0).v r r (add_zero r) := by
  simp only [moduleComponent, Cocycle.homOf, Cocycle.mk, DGNatTrans.dgApp_eq_dgClosedHom,
    ← DGFunctor.dgApp_homEquivDGCycles_apply, Equiv.apply_symm_apply]

namespace WantedExt.AlgebraicGeometry.RelativeCalabiYauFoundationsWanted

/-- Assemble the literal closed cochain as the actual module map to its fixed shift. -/
@[nolint defsWithUnderscore]
public noncomputable def shifted_dg_module_map (k : Type u) [Field k] (C : DGCat k)
    (M N : RightModule k C) (n : ℤ) (a : DGHom k n M N)
    (h : dgDifferential k n a = 0) (S : ModuleShiftModel N n) : ShiftedModuleMapModel n a h S where
  map := (DGFunctor.homEquivDGCycles k M S.module).symm ⟨shiftedCycle a S, shiftedCycle_mem a h S⟩
  component_eq x r := by
    have hv : (S.valueIso x).inv.f r ≫ (S.valueIso x).hom.f r = 𝟙 _ := by
      rw [← HomologicalComplex.comp_f, Iso.inv_hom_id, HomologicalComplex.id_f]
    rw [component_symm_f, shiftedCycle_app, shiftedComponent_v]
    simp only [Category.assoc]
    rw [reassoc_of% hv, Iso.inv_hom_id, Category.comp_id]

end WantedExt.AlgebraicGeometry.RelativeCalabiYauFoundationsWanted
