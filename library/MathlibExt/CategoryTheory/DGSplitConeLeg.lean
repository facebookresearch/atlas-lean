/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.CategoryTheory.DGHomogeneousShiftComparison
public import MathlibExt.CategoryTheory.DGModuleCone
public import MathlibExt.CategoryTheory.DGModuleConeShiftModelsShiftedModuleMap

/-!
# A shifted projection from a module cone

Compose the native degree-one projection with a given module map. The
comparison from the shifted cone contributes the Koszul sign of a
composition in degrees `-n` and one, which we cancel before shifting the
target.
-/

public noncomputable section

open CategoryTheory Opposite CochainComplex CochainComplex.HomComplex
open MathlibExt.DGSource MathlibExt.CategoryTheory.DGModelContracts
open MathlibExt.CategoryTheory.DGQuasiFunctorModels
open MathlibExt.CategoryTheory.DGModuleConeShiftModels
open MathlibExt.CategoryTheory.DGHomogeneousShiftComparison
open WantedExt.AlgebraicGeometry.RelativeCalabiYauFoundationsWanted

namespace MathlibExt.CategoryTheory.DGSplitConeLeg

universe u
variable {k : Type u} [Field k] {A : DGCat k} {M N V : RightModule k A}
  {n : ℤ} {f : M ⟶ N}

set_option backward.isDefEq.respectTransparency false

set_option maxHeartbeats 600000 in
-- The component calculation expands two graded compositions and two chosen shifts.
/-- Over a field, let `Q` be a module cone of `f : M ⟶ N`. For any map
`p : M ⟶ V` and chosen shifts of the cone and `V` by `-n` and `1 - n`, there
is a module map between these shifts whose components are the first cone
projection followed by `p` in every degree. -/
theorem exists_leg (Q : ModuleConeModel f) (p : M ⟶ V)
    (S : ModuleShiftModel Q.module (-n)) (T : ModuleShiftModel V (1 - n)) :
    ∃ l : S.module ⟶ T.module,
      ∀ (x : Aᵒᵖ) (r : ℤ),
        (moduleComponent l x).f r ≫ (T.valueIso x).hom.f r ≫
          ((V.toEnrichedFunctor.obj x).shiftFunctorObjXIso (1 - n) r (r + 1 - n)
            (by omega)).hom =
        (S.valueIso x).hom.f r ≫
          ((Q.module.toEnrichedFunctor.obj x).shiftFunctorObjXIso (-n) r (r - n)
            (by omega)).hom ≫
          (Q.valueIso x).hom.f (r - n) ≫
          (mappingCone.fst (moduleComponent f x)).val.v (r - n) (r + 1 - n) (by omega) ≫
          (moduleComponent p x).f (r + 1 - n) := by
  obtain ⟨a, ha, ea, _⟩ := exists_comparison S
  let u := dgComp k a Q.projection (show -n + 1 = 1 - n by omega)
  let b := (-n * 1).negOnePow • dgComp k u (moduleCycle p) (add_zero _)
  have hu : dgDifferential k (1 - n) u = 0 := by
    unfold u
    rw [dgDifferential_dgComp, ha, Q.projection_closed, zero_dgComp, dgComp_zero,
      smul_zero, add_zero]
  have hb : dgDifferential k (1 - n) b = 0 := by
    have hp : dgDifferential k 0 (moduleCycle p) = 0 :=
      (mem_dgCycles k).mp (DGFunctor.homEquivDGCycles k _ _ p).property
    unfold b
    rw [Units.smul_def, map_zsmul, dgDifferential_dgComp, hu, hp, zero_dgComp, dgComp_zero,
      smul_zero, add_zero, smul_zero]
  let l := shifted_dg_module_map k A _ _ _ b hb T
  refine ⟨l.map, fun x r => ?_⟩
  have component (s : ℤ) (e : r + (1 - n) = s) :
      (moduleComponent l.map x).f r ≫ (T.valueIso x).hom.f r ≫
        ((V.toEnrichedFunctor.obj x).shiftFunctorObjXIso (1 - n) r s e.symm).hom =
      (DGFunctor.dgApp k (1 - n) x b : Cochain _ _ (1 - n)).v r s e := by
    subst s
    exact l.component_eq x r
  have proj (s t : ℤ) (e : s + 1 = t) :
      (DGFunctor.dgApp k 1 x Q.projection : Cochain _ _ 1).v s t e =
        (Q.valueIso x).hom.f s ≫ (mappingCone.fst (moduleComponent f x)).val.v s t e := by
    subst t
    exact Q.projection_eq x s
  rw [component _ (by omega)]
  unfold b u
  rw [Units.smul_def, map_zsmul, ← Units.smul_def, DGFunctor.dgApp_dgComp,
    DGFunctor.dgApp_dgComp, Cochain.units_smul_v,
    dgComp_v k _ _ _ r (r + 1 - n) (r + 1 - n) (by omega) (add_zero _),
    dgComp_v k _ _ _ r (r - n) (r + 1 - n) (by omega) (by omega),
    mul_zero, Int.negOnePow_zero, one_smul, Linear.units_smul_comp, smul_smul,
    Int.units_mul_self, one_smul, ea, proj, moduleComponent_f p, moduleCycle,
    DGFunctor.dgApp_homEquivDGCycles_apply, DGNatTrans.dgApp_eq_dgClosedHom]
  simp only [Category.assoc]

end MathlibExt.CategoryTheory.DGSplitConeLeg
