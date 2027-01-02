/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.CategoryTheory.DGModuleUniversalConeModels
public import MathlibExt.CategoryTheory.DGModuleCone

/-!
# Descent from a cone of right DG modules

Evaluate the null-homotopy at each object and descend along the cochain mapping cone.
For an action of degree `p`, the sign on the shifted summand matches the sign from moving
the action past the degree `-1` homotopy.
-/

noncomputable section

open CategoryTheory MathlibExt.DGSource
open MathlibExt.CategoryTheory.DGModelContracts
open MathlibExt.CategoryTheory.DGQuasiFunctorModels
open MathlibExt.CategoryTheory.DGModuleConeShiftModels
open MathlibExt.CategoryTheory.DGModuleUniversalConeModels
open CochainComplex CochainComplex.HomComplex

universe u

set_option backward.isDefEq.respectTransparency false

namespace MathlibExt.CategoryTheory.DGDiagramConeDesc

variable {k : Type u} [Field k] {C : DGCat k} {M N V : RightModule k C}
    (f : M ⟶ N) (Q : ModuleConeModel f) (b : N ⟶ V) (h : DGHom k (-1) M V)
    (boundary : dgDifferential k (-1) h = moduleCycle (f ≫ b))

include boundary in
private lemma component_boundary (x : Cᵒᵖ) :
    δ (-1) 0 (DGFunctor.dgApp k (-1) x h : Cochain _ _ (-1)) =
      Cochain.ofHom (moduleComponent f x ≫ moduleComponent b x) := by
  have e := DGFunctor.dgApp_dgDifferential k h x
  rw [dgDifferential_linearHomComplex] at e
  refine e.symm.trans ?_
  rw [boundary, ← moduleComponent_comp]
  change (DGFunctor.dgApp k 0 x (moduleCycle (f ≫ b)) : Cochain _ _ 0) = _
  refine Cochain.ext₀ _ _ fun p => ?_
  rw [Cochain.ofHom_v, moduleComponent_f, moduleCycle, DGFunctor.dgApp_homEquivDGCycles_apply,
    DGNatTrans.dgApp_eq_dgClosedHom]

private def component (boundary : dgDifferential k (-1) h = moduleCycle (f ≫ b)) (x : Cᵒᵖ) :
    Q.module.toEnrichedFunctor.obj x ⟶ V.toEnrichedFunctor.obj x :=
  (Q.valueIso x).hom ≫ mappingCone.desc (moduleComponent f x)
    (DGFunctor.dgApp k (-1) x h) (moduleComponent b x) (component_boundary f b h boundary x)

private lemma naturality {x y : Cᵒᵖ} (p : ℤ) (a : DGHom k p x y) :
    dgComp k (Q.module.toEnrichedFunctor.dgMap p a)
        (Cochain.ofHom (component f Q b h boundary y) : DGHom k 0 _ _) (add_zero p) =
      dgComp k (Cochain.ofHom (component f Q b h boundary x) : DGHom k 0 _ _)
        (V.toEnrichedFunctor.dgMap p a) (zero_add p) := by
  refine Cochain.ext _ _ (fun r q hrq => ?_)
  subst q
  have sign : p.negOnePow • ((M.toEnrichedFunctor.dgMap p a : Cochain _ _ p).v
      (r + 1) (r + p + 1) (by omega) ≫ (DGFunctor.dgApp k (-1) y h : Cochain _ _ (-1)).v
      (r + p + 1) (r + p) (by omega)) =
      (DGFunctor.dgApp k (-1) x h : Cochain _ _ (-1)).v (r + 1) r (by omega) ≫
      (V.toEnrichedFunctor.dgMap p a : Cochain _ _ p).v r (r + p) rfl := by
    have e := DGFunctor.dgComp_dgMap_dgApp k h a rfl (add_comm _ _)
    have e' := congrArg (fun z : Cochain _ _ (p + -1) => z.v (r + 1) (r + p) (by omega)) e
    rw [dgComp_v k _ _ _ (r + 1) (r + p + 1) (r + p) (by omega) (by omega),
      Cochain.units_smul_v, dgComp_v k _ _ _ (r + 1) r (r + p) (by omega) rfl] at e'
    simpa only [mul_neg_one, neg_one_mul, Int.negOnePow_neg, smul_smul, Int.units_mul_self,
      one_smul] using e'
  rw [dgComp_v k _ _ _ r (r + p) (r + p) rfl (add_zero _),
    dgComp_v k _ _ _ r r (r + p) (add_zero _) rfl, Cochain.ofHom_v, Cochain.ofHom_v]
  simp only [mul_zero, zero_mul, Int.negOnePow_zero, one_smul, component,
    HomologicalComplex.comp_f, Category.assoc]
  rw [← Category.assoc, Q.action_eq, Category.assoc]
  congr 1
  rw [mappingCone.ext_from_iff _ (r + 1) r rfl]
  simp only [coneActionDegree, Preadditive.add_comp, Preadditive.comp_add,
    Category.assoc, Linear.units_smul_comp, Linear.comp_units_smul,
    mappingCone.inl_v_fst_v_assoc, mappingCone.inr_f_fst_v_assoc,
    mappingCone.inl_v_snd_v_assoc, mappingCone.inr_f_snd_v_assoc,
    mappingCone.inl_v_desc_f, mappingCone.inr_f_desc_f, mappingCone.inl_v_desc_f_assoc,
    mappingCone.inr_f_desc_f_assoc, Limits.zero_comp, smul_zero, add_zero, zero_add,
    sign, moduleComponent_dgMap, and_self]

end MathlibExt.CategoryTheory.DGDiagramConeDesc

namespace WantedExt.AlgebraicGeometry.DGInductionDiagramFoundationsWanted

open MathlibExt.CategoryTheory.DGDiagramConeDesc

/-- The native cone descent has its full degree -1 homotopy block fixed. -/
@[nolint defsWithUnderscore]
public def dg_diagram_cone_desc (k : Type u) [Field k] (C : DGCat k)
    (M N V : RightModule k C) (f : M ⟶ N) (Q : ModuleConeModel f) (b : N ⟶ V)
    (h : DGHom k (-1) M V) (boundary : dgDifferential k (-1) h = moduleCycle (f ≫ b)) :
  ModuleConeDescModel f Q b h boundary where
  map := DGNatTrans.ofDGApp
    (fun x => (Cochain.ofHom (component f Q b h boundary x) : DGHom k 0 _ _))
    (fun x => by rw [mem_dgCycles, dgDifferential_linearHomComplex]; exact δ_ofHom _)
    (fun p a => naturality f Q b h boundary p a)
  normalized x r := by
    rw [moduleComponent_f, DGNatTrans.dgApp_ofDGApp, Cochain.ofHom_v,
      component, HomologicalComplex.comp_f,
      ← mappingCone.ofHom_desc _ _ _ (component_boundary f b h boundary x), Cochain.ofHom_v]

end WantedExt.AlgebraicGeometry.DGInductionDiagramFoundationsWanted
