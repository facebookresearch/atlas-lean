/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.CategoryTheory.DGModuleCone
public import MathlibExt.CategoryTheory.DGModuleConeShiftModelsShiftedModuleMap
public import MathlibExt.CategoryTheory.DGRelativeCalabiYauModels

/-!
# Homogeneous operators for the two cone matrices

The chosen cones of module maps carry pointwise comparison isomorphisms.
Transport the graded inclusion and retraction through these isomorphisms and
compute their differentials. The DG Leibniz rule then gives both closed cone
matrices associated to a primitive of a negative composite.
-/

public noncomputable section

open CategoryTheory Limits MonoidalCategory Opposite
open MathlibExt.DGSource MathlibExt.CategoryTheory.DGModelContracts
open MathlibExt.CategoryTheory.DGQuasiFunctorModels
open MathlibExt.CategoryTheory.DGModuleConeShiftModels
open MathlibExt.Algebra.Homology.DGCyclicMixedModels
open CochainComplex CochainComplex.HomComplex

namespace MathlibExt.CategoryTheory.DGRelativeConeClassOperators

universe u
variable {k : Type u} [Field k] {C : DGCat k} {M N V : RightModule k C} {f : M ⟶ N}

set_option backward.isDefEq.respectTransparency false

private def sourceBlock (Q : ModuleConeModel f) (x : Cᵒᵖ) :
    Cochain (M.toEnrichedFunctor.obj x) (Q.module.toEnrichedFunctor.obj x) (-1) :=
  (mappingCone.inl (moduleComponent f x)).comp (Cochain.ofHom (Q.valueIso x).inv) (add_zero _)

private theorem sourceBlock_natural (Q : ModuleConeModel f) :
    DGFunctor.IsNatural (F := M) (G := Q.module) (n := -1) (sourceBlock Q) := by
  rw [DGFunctor.isNatural_iff]
  intro x y p a
  rw [dgComp_linearHomComplex, dgComp_linearHomComplex, smul_smul, mul_comm (-1) p,
    Int.units_mul_self, one_smul]
  refine Cochain.ext _ _ fun i j hij => ?_
  obtain ⟨r, rfl⟩ : ∃ r : ℤ, i = r + 1 := ⟨i - 1, by omega⟩
  obtain rfl : j = r + p := by omega
  rw [Cochain.units_smul_v, Cochain.comp_v _ _ _ (r + 1) (r + p + 1) (r + p)
      (by omega) (by omega),
    Cochain.comp_v _ _ _ (r + 1) r (r + p) (by omega) rfl, sourceBlock, sourceBlock,
    Cochain.comp_v _ _ _ (r + p + 1) (r + p) (r + p) (by omega) (by omega),
    Cochain.comp_v _ _ _ (r + 1) r r (by omega) (by omega), Cochain.ofHom_v, Cochain.ofHom_v]
  rw [← cancel_mono ((Q.valueIso y).hom.f (r + p))]
  simp only [Category.assoc, Linear.units_smul_comp, Q.action_eq, ← HomologicalComplex.comp_f,
    Iso.inv_hom_id, HomologicalComplex.id_f, Category.comp_id]
  rw [← Category.assoc ((Q.valueIso x).inv.f r), ← HomologicalComplex.comp_f,
    Iso.inv_hom_id, HomologicalComplex.id_f, Category.id_comp, coneActionDegree]
  simp only [Preadditive.comp_add, Linear.comp_units_smul, Linear.units_smul_comp,
    mappingCone.inl_v_fst_v_assoc, mappingCone.inl_v_snd_v_assoc, zero_comp, add_zero,
    mul_neg_one, Int.negOnePow_neg]

private def targetBlock (Q : ModuleConeModel f) (x : Cᵒᵖ) :
    Cochain (Q.module.toEnrichedFunctor.obj x) (N.toEnrichedFunctor.obj x) 0 :=
  (Cochain.ofHom (Q.valueIso x).hom).comp (mappingCone.snd (moduleComponent f x)) (zero_add _)

private theorem targetBlock_natural (Q : ModuleConeModel f) :
    DGFunctor.IsNatural (F := Q.module) (G := N) (n := 0) (targetBlock Q) := by
  rw [DGFunctor.isNatural_iff]
  intro x y p a
  rw [dgComp_linearHomComplex, dgComp_linearHomComplex]
  simp only [mul_zero, zero_mul, Int.negOnePow_zero, one_smul]
  refine Cochain.ext _ _ fun r j hrj => ?_
  obtain rfl : j = r + p := by omega
  rw [Cochain.comp_v _ _ _ r (r + p) (r + p) rfl (by omega),
    Cochain.comp_v _ _ _ r r (r + p) (by omega) rfl, targetBlock, targetBlock,
    Cochain.comp_v _ _ _ (r + p) (r + p) (r + p) (by omega) (by omega),
    Cochain.comp_v _ _ _ r r r (by omega) (by omega), Cochain.ofHom_v, Cochain.ofHom_v,
    ← Category.assoc, Q.action_eq, coneActionDegree]
  simp only [Category.assoc, Preadditive.add_comp, mappingCone.inl_v_snd_v,
    mappingCone.inr_f_snd_v, comp_zero, Category.comp_id, zero_add]

private def gradedInclusion (Q : ModuleConeModel f) : DGHom k (-1) M Q.module :=
  (DGFunctor.dgHomEquiv k M Q.module (-1)).symm
    ⟨sourceBlock Q, DGFunctor.mem_natTransSubmodule.mpr (sourceBlock_natural Q)⟩

private def gradedRetraction (Q : ModuleConeModel f) : DGHom k 0 Q.module N :=
  (DGFunctor.dgHomEquiv k Q.module N 0).symm
    ⟨targetBlock Q, DGFunctor.mem_natTransSubmodule.mpr (targetBlock_natural Q)⟩

private theorem inclusion_d (Q : ModuleConeModel f) :
    dgDifferential k (-1) (gradedInclusion Q) =
      dgComp k (moduleCycle f) (moduleCycle Q.inclusion) (by decide) := by
  refine DGFunctor.dgHom_ext k fun x => ?_
  rw [DGFunctor.dgApp_dgDifferential, DGFunctor.dgApp_dgComp, dgDifferential_linearHomComplex,
    gradedInclusion, DGFunctor.dgApp_dgHomEquiv_symm_apply]
  change δ (-1) 0 (sourceBlock Q x) = _
  rw [sourceBlock, δ_comp_ofHom, mappingCone.δ_inl]
  refine Cochain.ext _ _ fun r s hrs => ?_
  obtain rfl : r = s := by omega
  rw [Cochain.comp_v _ _ _ r r r (add_zero _) (add_zero _), Cochain.ofHom_v,
    Cochain.ofHom_v, HomologicalComplex.comp_f, ← Q.inclusion_eq, Category.assoc,
    Category.assoc, ← HomologicalComplex.comp_f, Iso.hom_inv_id, HomologicalComplex.id_f,
    Category.comp_id, dgComp_v k _ _ _ r r r (add_zero _) (add_zero _), zero_mul,
    Int.negOnePow_zero, one_smul]
  simp only [moduleComponent_f, DGNatTrans.dgApp_eq_dgClosedHom, moduleCycle,
    DGFunctor.dgApp_homEquivDGCycles_apply]

private theorem retraction_d (Q : ModuleConeModel f) :
    dgDifferential k 0 (gradedRetraction Q) =
      -dgComp k Q.projection (moduleCycle f) (by decide) := by
  refine DGFunctor.dgHom_ext k fun x => ?_
  rw [DGFunctor.dgApp_dgDifferential, map_neg, DGFunctor.dgApp_dgComp,
    dgDifferential_linearHomComplex, gradedRetraction, DGFunctor.dgApp_dgHomEquiv_symm_apply,
    dgComp_linearHomComplex]
  change δ 0 1 (targetBlock Q x) = _
  rw [targetBlock, δ_ofHom_comp, mappingCone.δ_snd, Cochain.comp_neg, mul_zero,
    Int.negOnePow_zero, one_smul]
  congr 1
  refine Cochain.ext _ _ fun r s hrs => ?_
  obtain rfl : s = r + 1 := by omega
  rw [Cochain.comp_v _ _ _ r r (r + 1) (add_zero _) rfl,
    Cochain.comp_v _ _ _ r (r + 1) (r + 1) rfl (add_zero _),
    Cochain.comp_v _ _ _ r (r + 1) (r + 1) rfl (add_zero _), Cochain.ofHom_v,
    Q.projection_eq, Category.assoc, Cochain.ofHom_v, moduleComponent_f,
    DGNatTrans.dgApp_eq_dgClosedHom, moduleCycle, DGFunctor.dgApp_homEquivDGCycles_apply]

variable {i j : ℤ}

set_option maxHeartbeats 600000 in
-- The proof compares compositions in the enriched functor category degree by degree.
/-- For right DG modules over a field and consecutive degrees `i + 1 = j`,
a closed map `a` of degree `j` and a degree-`i` primitive of the negative
postcomposition by `f` lift to a closed degree-`i` map into any given model
of its cone. The two entries are measured through the chosen value isomorphisms. -/
theorem exists_lift (Q : ModuleConeModel f) (e : i + 1 = j)
    (a : DGHom k j V M) (h : DGHom k i V N)
    (ha : dgDifferential k j a = 0)
    (hh : dgDifferential k i h = -degreeCast (dgHomComplex k V N) e.symm
      (dgComp k a (moduleCycle f) (add_zero j))) :
    ∃ l : DGHom k i V Q.module, dgDifferential k i l = 0 ∧
      ∀ (x : Cᵒᵖ) (r s : ℤ) (hrs : r + i = s),
        (DGFunctor.dgApp k i x l : Cochain _ _ i).v r s hrs ≫ (Q.valueIso x).hom.f s =
          (DGFunctor.dgApp k j x a : Cochain _ _ j).v r (s + 1) (by omega) ≫
            (mappingCone.inl (moduleComponent f x)).v (s + 1) s (by omega) +
          (DGFunctor.dgApp k i x h : Cochain _ _ i).v r s hrs ≫
            (mappingCone.inr (moduleComponent f x)).f s := by
  refine ⟨j.negOnePow • dgComp k a (gradedInclusion Q) (by omega) +
    dgComp k h (moduleCycle Q.inclusion) (add_zero _), ?_, ?_⟩
  · subst j
    change dgDifferential k i h = -dgComp k a (moduleCycle f) (add_zero _) at hh
    have hc : dgDifferential k 0 (moduleCycle Q.inclusion) = 0 :=
      (mem_dgCycles k).mp (DGFunctor.homEquivDGCycles k _ _ Q.inclusion).property
    rw [map_add, Units.smul_def, map_zsmul, ← Units.smul_def,
      dgDifferential_dgComp, dgDifferential_dgComp, ha, zero_dgComp, zero_add, inclusion_d,
      smul_smul, Int.units_mul_self, one_smul, hh, hc, dgComp_zero, smul_zero,
      add_zero (dgComp _ _ _ _),
      neg_dgComp, dgComp_assoc k a (moduleCycle f) (moduleCycle Q.inclusion) (add_zero _)
        (show 0 + 0 = 0 by decide) (by omega), add_neg_cancel]
  · intro x r s hrs
    rw [map_add, Units.smul_def, map_zsmul, ← Units.smul_def,
      DGFunctor.dgApp_dgComp, DGFunctor.dgApp_dgComp, Cochain.add_v, Cochain.units_smul_v,
      dgComp_v k _ _ _ r (s + 1) s (by omega) (by omega),
      dgComp_v k _ _ _ r s s hrs (add_zero _), mul_neg_one, Int.negOnePow_neg, smul_smul,
      Int.units_mul_self, one_smul, mul_zero, Int.negOnePow_zero, one_smul,
      gradedInclusion, DGFunctor.dgApp_dgHomEquiv_symm_apply, moduleCycle,
      DGFunctor.dgApp_homEquivDGCycles_apply, ← DGNatTrans.dgApp_eq_dgClosedHom,
      ← moduleComponent_f Q.inclusion x s]
    change (_ ≫ (sourceBlock Q x).v _ _ _ + _ ≫ _) ≫ _ = _
    rw [sourceBlock, Cochain.comp_v _ _ _ (s + 1) s s (by omega) (add_zero _)]
    simp only [Cochain.ofHom_v, Preadditive.add_comp, Category.assoc, Q.inclusion_eq,
      ← HomologicalComplex.comp_f, Iso.inv_hom_id, HomologicalComplex.id_f, Category.comp_id]

open MathlibExt.CategoryTheory.DGRelativeCalabiYauModels
open MathlibExt.CategoryTheory.DGBimoduleEnvelopingModels
open MathlibExt.Algebra.Homology.DGCategoryTraceModels

variable {A B : DGCat k} {S : NegativeTraceSystem k} {g : A ⟶ B}
  {DA : CYCategoryData S A} {DB : CYCategoryData S B}

set_option maxHeartbeats 600000 in
-- The proof compares compositions in the enriched functor category degree by degree.
/-- For a relative CY context over a field, a closed degree-`j` map from
the pushed dual replacement to the target bar and a degree-`i` primitive of
its negative precomposition with the dual counit descend to a closed map of
degree `j = i + 1` from any chosen cone of the dual counit to the target bar.
The shifted block is the primitive times `(-1)^i`. -/
theorem exists_desc (F : RelativeCYContext S g DA DB)
    (Q : ModuleConeModel F.dualCounit.map) (e : i + 1 = j)
    (b : DGHom k j F.dualPush.replacement.module DB.bar.module)
    (h : DGHom k i DB.inverse.replacement.module DB.bar.module)
    (hb : dgDifferential k j b = 0)
    (hh : dgDifferential k i h =
      -degreeCast (dgHomComplex k DB.inverse.replacement.module DB.bar.module) e.symm
        (dgComp k (moduleCycle F.dualCounit.map) b (zero_add j))) :
    ∃ l : DGHom k j Q.module DB.bar.module, dgDifferential k j l = 0 ∧
      ∀ (x : (enveloping B B)ᵒᵖ) (r s : ℤ) (hrs : r + j = s),
        (DGFunctor.dgApp k j x l : Cochain _ _ j).v r s hrs =
          (Q.valueIso x).hom.f r ≫
            ((mappingCone.fst (moduleComponent F.dualCounit.map x)).val.v r (r + 1) rfl ≫
              (i.negOnePow • (DGFunctor.dgApp k i x h : Cochain _ _ i).v
                (r + 1) s (by omega)) +
            (mappingCone.snd (moduleComponent F.dualCounit.map x)).v r r (add_zero _) ≫
              (DGFunctor.dgApp k j x b : Cochain _ _ j).v r s hrs) := by
  refine ⟨dgComp k Q.projection h (by omega) +
    dgComp k (gradedRetraction Q) b (zero_add _), ?_, ?_⟩
  · subst j
    change dgDifferential k i h = -dgComp k (moduleCycle F.dualCounit.map) b (zero_add _) at hh
    rw [map_add, dgDifferential_dgComp, dgDifferential_dgComp, Q.projection_closed,
      zero_dgComp, zero_add, hh, dgComp_neg, Int.negOnePow_one, Units.neg_smul, one_smul,
      neg_neg, retraction_d, hb, dgComp_zero, smul_zero, add_zero (dgComp _ _ _ _), neg_dgComp,
      dgComp_assoc k Q.projection (moduleCycle F.dualCounit.map) b (by decide)
        (zero_add _) (by omega),
      add_neg_cancel]
  · intro x r s hrs
    rw [map_add, DGFunctor.dgApp_dgComp, DGFunctor.dgApp_dgComp, Cochain.add_v,
      dgComp_v k _ _ _ r (r + 1) s rfl (by omega),
      dgComp_v k _ _ _ r r s (add_zero _) hrs, one_mul, zero_mul, Int.negOnePow_zero,
      one_smul, Q.projection_eq, gradedRetraction, DGFunctor.dgApp_dgHomEquiv_symm_apply]
    change _ + (targetBlock Q x).v _ _ _ ≫ _ = _
    rw [targetBlock, Cochain.comp_v _ _ _ r r r (add_zero _) (add_zero _)]
    simp only [Cochain.ofHom_v, Preadditive.comp_add, Category.assoc, Linear.comp_units_smul]

end MathlibExt.CategoryTheory.DGRelativeConeClassOperators
