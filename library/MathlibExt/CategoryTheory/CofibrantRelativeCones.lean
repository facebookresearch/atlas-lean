/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.CategoryTheory.DGRelativeCalabiYauModels
import MathlibExt.CategoryTheory.ConeDiskLifting
import MathlibExt.AlgebraicGeometry.DGModuleBiproductMap

/-!
# The relative Calabi–Yau counit cones and their target shifts

Use the given counit and dual counit to form the two cones. Lifting first on
the target summand and then applying `ConeDiskLifting.liftPrimitive` on the
source summand proves cofibrancy. For each of the three shifts we transport
the lifting problem to a homogeneous cocycle on the unshifted source.
-/
set_option backward.isDefEq.respectTransparency false

namespace WantedExt.AlgebraicGeometry.RelativeCalabiYauFoundationsWanted

open CategoryTheory
open MathlibExt.DGSource
open MathlibExt.CategoryTheory.DGModelContracts
open MathlibExt.CategoryTheory.DGQuasiFunctorModels
open MathlibExt.CategoryTheory.PerfectDGModuleModels
open MathlibExt.CategoryTheory.DGScalarExtensionModels
open MathlibExt.CategoryTheory.DGBimoduleEnvelopingModels
open MathlibExt.CategoryTheory.DGBarDiagonalModels
open MathlibExt.CategoryTheory.DGCalabiYauMapModels
open MathlibExt.CategoryTheory.DGModuleConeShiftModels
open MathlibExt.CategoryTheory.DGBimodulePushforwardModels
open MathlibExt.CategoryTheory.DGRelativeCalabiYauModels
open MathlibExt.Algebra.Homology.DGCategoryCyclicBarModels
open MathlibExt.Algebra.Homology.DGCategoryTraceModels
open MathlibExt.Algebra.Homology.RelativeCyclicGluing
open CochainComplex.HomComplex

open CochainComplex Opposite
open MathlibExt.CategoryTheory.DGModuleBiproductModels
open MathlibExt.CategoryTheory.RelativeModuleShifts MathlibExt.CategoryTheory.ConeDiskLifting

universe u

noncomputable section

section

variable {k : Type u} [Field k] {C : DGCat k} {M N : RightModule k C}

/-- Evaluate `Compatible` at specified output degrees. -/
private theorem compatible_v {n : ℤ}
    {z : ∀ x, Cochain (M.toEnrichedFunctor.obj x) (N.toEnrichedFunctor.obj x) n}
    (hz : Compatible M N n z) {x y : Cᵒᵖ} {p : ℤ} (a : DGHom k p x y)
    (r s i j : ℤ) (h : r + p = s) (hi : r + n = i) (hj : s + n = j) :
    (M.toEnrichedFunctor.dgMap p a : Cochain _ _ p).v r s h ≫ (z y).v s j hj =
      (n * p).negOnePow • ((z x).v r i hi ≫
        (N.toEnrichedFunctor.dgMap p a : Cochain _ _ p).v i j (by omega)) := by
  subst i j
  exact hz a r s h

private theorem inl_action (f : M ⟶ N) {x y : Cᵒᵖ} {p : ℤ} (a : DGHom k p x y)
    (r s i j : ℤ) (h : r + p = s) (hi : i + -1 = r) (hj : j + -1 = s) :
    (mappingCone.inl (moduleComponent f x)).v i r hi ≫ coneAction f x y p r s h a =
      p.negOnePow • ((M.toEnrichedFunctor.dgMap p a : Cochain _ _ p).v i j (by omega) ≫
        (mappingCone.inl (moduleComponent f y)).v j s hj) := by
  obtain rfl : i = r + 1 := by omega
  obtain rfl : j = s + 1 := by omega
  simp [coneAction, Linear.comp_units_smul, Linear.units_smul_comp]

private theorem cone_cofibrant (hM : IsCofibrantModule M) (hN : IsCofibrantModule N)
    (f : M ⟶ N) : IsCofibrantModule (coneModule f) := by
  intro E P q hq g
  obtain ⟨b, hb⟩ := hN _ _ q hq (coneInclusion f ≫ g)
  have hb' (x : Cᵒᵖ) : moduleComponent b x ≫ moduleComponent q x =
      mappingCone.inr (moduleComponent f x) ≫ moduleComponent g x := by
    rw [← moduleComponent_comp, hb, moduleComponent_comp]
    ext i : 1
    have h := (coneModelOfMap f).inclusion_eq x i
    simp only [coneModelOfMap, Iso.refl_hom, HomologicalComplex.id_f, Category.comp_id] at h
    rw [HomologicalComplex.comp_f, HomologicalComplex.comp_f, h]
  let z (x : Cᵒᵖ) := (mappingCone.inl (moduleComponent f x)).comp
    (Cochain.ofHom (moduleComponent g x)) (add_zero _)
  have hz : Compatible M P (-1) z := by
    intro x y p a r s h
    have hn := congrArg ((mappingCone.inl (moduleComponent f x)).v r (r + -1) rfl ≫ ·)
      (moduleComponent_dgMap g a (r + -1) (s + -1) (by omega))
    rw [coneModule_dgMap_v, ← Category.assoc, inl_action f a _ _ r s _ rfl rfl,
      Linear.units_smul_comp, Category.assoc] at hn
    simpa [z, smul_smul] using congrArg (p.negOnePow • ·) hn
  have hd (x : Cᵒᵖ) : δ (-1) 0 (z x) =
      Cochain.ofHom (moduleComponent (f ≫ b) x ≫ moduleComponent q x) := by
    rw [moduleComponent_comp, Category.assoc, hb']
    dsimp only [z]
    rw [δ_comp_ofHom, mappingCone.δ_inl, ← Cochain.ofHom_comp, Category.assoc]
  obtain ⟨c, hc, hcδ, hcz⟩ := liftPrimitive hM q hq (f ≫ b) z hz hd
  let d (x : Cᵒᵖ) := mappingCone.desc (moduleComponent f x) (c x) (moduleComponent b x)
    (by rw [hcδ, moduleComponent_comp])
  have hd' : ∀ {x y : Cᵒᵖ} {p : ℤ} (a : DGHom k p x y) (r s : ℤ) (h : r + p = s),
      ((coneModule f).toEnrichedFunctor.dgMap p a : Cochain _ _ p).v r s h ≫ (d y).f s =
        (d x).f r ≫ (E.toEnrichedFunctor.dgMap p a : Cochain _ _ p).v r s h := by
    intro x y p a r s h
    rw [coneModule_dgMap_v]
    apply mappingCone.ext_from (moduleComponent f x) (r + 1) r rfl
    · rw [← Category.assoc, inl_action f a _ _ (r + 1) (s + 1) _ (by omega) (by omega)]
      have hh := compatible_v hc a (r + 1) (s + 1) r s (by omega) (by omega) (by omega)
      simp [d, Linear.units_smul_comp, hh, smul_smul]
    · simp [coneAction, d, Linear.comp_units_smul, Linear.units_smul_comp, moduleComponent_dgMap]
  refine ⟨assemble d hd', ?_⟩
  apply moduleMap_ext_of_components
  intro x
  rw [moduleComponent_comp, component_assemble]
  ext i : 1
  rw [HomologicalComplex.comp_f]
  apply mappingCone.ext_from (moduleComponent f x) (i + 1) i rfl
  · simpa [d, z] using Cochain.congr_v (hcz x) (i + 1) i (by omega)
  · simpa [d] using congrArg (fun t => t.f i) (hb' x)

/-- Evaluate `Cocycle.equivHomShift'` in the original degree by `Cochain.leftShift_v`. -/
private theorem fromShift_f {X Y : Cochains k} (n : ℤ) (z : Cocycle X Y (-n)) (r : ℤ) :
    ((Cocycle.equivHomShift' n (-n) (neg_add_cancel n)).symm z).f r =
      (n * (n - 1) / 2).negOnePow • z.val.v (r + n) r (by omega) := by
  simp [Cocycle.equivHomShift'_symm_apply, Cochain.leftShift_v z.val n 0
    (neg_add_cancel n) r r (add_zero r)
    (r + n) (by omega), shiftFunctorObjXIso]

private theorem shift_square (n : ℤ)
    (z : ∀ x, Cocycle (M.toEnrichedFunctor.obj x) (N.toEnrichedFunctor.obj x) (-n))
    {x y : Cᵒᵖ} {p : ℤ} (a : DGHom k p x y)
    (r s i j : ℤ) (h : r + p = s) (hi : i + -n = r) (hj : j + -n = s) :
    ((regrade M n).toEnrichedFunctor.dgMap p a : Cochain _ _ p).v r s h ≫
        ((Cocycle.equivHomShift' n (-n) (neg_add_cancel n)).symm (z y)).f s =
      ((Cocycle.equivHomShift' n (-n) (neg_add_cancel n)).symm (z x)).f r ≫
        (N.toEnrichedFunctor.dgMap p a : Cochain _ _ p).v r s h ↔
      (M.toEnrichedFunctor.dgMap p a : Cochain _ _ p).v i j (by omega) ≫ (z y).val.v j s hj =
        (-n * p).negOnePow • ((z x).val.v i r hi ≫
          (N.toEnrichedFunctor.dgMap p a : Cochain _ _ p).v r s h) := by
  obtain rfl : i = r + n := by omega
  obtain rfl : j = s + n := by omega
  rw [regrade_action, fromShift_f, fromShift_f, Linear.comp_units_smul, Linear.units_smul_comp,
    Linear.units_smul_comp, neg_mul, Int.negOnePow_neg]
  rw [(MulAction.injective _).eq_iff]
  constructor <;> intro he <;> simpa [smul_smul] using congrArg ((n * p).negOnePow • ·) he

private theorem regrade_cofibrant (hM : IsCofibrantModule M) (n : ℤ) :
    IsCofibrantModule (regrade M n) := by
  intro E P q hq g
  let z (x : Cᵒᵖ) : Cocycle (M.toEnrichedFunctor.obj x) (P.toEnrichedFunctor.obj x) (-n) :=
    Cocycle.equivHomShift' n (-n) (neg_add_cancel n) (moduleComponent g x)
  have ez (x : Cᵒᵖ) : moduleComponent g x =
      (Cocycle.equivHomShift' n (-n) (neg_add_cancel n)).symm (z x) :=
    ((Cocycle.equivHomShift' n (-n) (neg_add_cancel n)).symm_apply_apply _).symm
  have hz : Compatible M P (-n) (fun x => (z x).val) := by
    intro x y p a r s h
    apply (shift_square n z a (r + -n) (s + -n) r s (by omega) rfl rfl).mp
    rw [← ez, ← ez, moduleComponent_dgMap]
  obtain ⟨w, hw, he⟩ := liftClosed hM q hq (-n) z hz
  let d (x : Cᵒᵖ) := (Cocycle.equivHomShift' n (-n) (neg_add_cancel n)).symm (w x)
  have hd : ∀ {x y : Cᵒᵖ} {p : ℤ} (a : DGHom k p x y) (r s : ℤ) (h : r + p = s),
      ((regrade M n).toEnrichedFunctor.dgMap p a : Cochain _ _ p).v r s h ≫ (d y).f s =
        (d x).f r ≫ (E.toEnrichedFunctor.dgMap p a : Cochain _ _ p).v r s h := by
    intro x y p a r s h
    apply (shift_square n w a r s (r + n) (s + n) h (by omega) (by omega)).mpr
    exact compatible_v hw a _ _ _ _ (by omega) (by omega) (by omega)
  refine ⟨assemble d hd, ?_⟩
  apply moduleMap_ext_of_components
  intro x
  rw [moduleComponent_comp, component_assemble, ez, ← he]
  ext i : 1
  simp [d, fromShift_f, Cocycle.postcomp, Linear.units_smul_comp]

/-- Equip `coneModelOfMap` with the lifting property of its two terms. -/
private def projectiveCone (X Y : DGDerivedModules k C) (f : X.obj ⟶ Y.obj) :
    CofibrantConeModel X Y f :=
  { coneModelOfMap f with cofibrant := cone_cofibrant X.2 Y.2 f }

private def projectiveShift (X : DGDerivedModules k C) (n : ℤ) : CofibrantShiftModel X n where
  module := regrade X.obj n
  valueIso _ := Iso.refl _
  action_eq x y p r a := by
    simp [regrade_action, shiftActionDegree, shiftFunctorObjXIso]
  cofibrant := regrade_cofibrant X.2 n

end

/-- Construct the actual counit-cone objects and target shifts, with no relative class assumption. -/
public noncomputable def relative_cy_cone_context (k : Type u) [Field k] (A B : DGCat k)
    (S : NegativeTraceSystem k) (f : A ⟶ B) (DA : CYCategoryData S A) (DB : CYCategoryData S B)
    (F : RelativeCYContext S f DA DB) (n : ℤ) : RelativeConeContext F n where
  coneCounit := projectiveCone (C := enveloping B B) (pushedDiagonal F.induction DA.bar)
    ⟨DB.bar.module, DB.bar.cofibrant⟩ F.counit.map
  coneDual := projectiveCone (C := enveloping B B)
    ⟨DB.inverse.replacement.module, DB.inverse.replacement.cofibrant⟩
    ⟨F.dualPush.replacement.module, F.dualPush.replacement.cofibrant⟩ F.dualCounit.map
  leftShift := projectiveShift (C := enveloping B B) _ (-n)
  middleShift := projectiveShift (C := enveloping B B)
    (pushedDiagonal F.induction DA.bar) (1 - n)
  rightShift := projectiveShift (C := enveloping B B) ⟨DB.bar.module, DB.bar.cofibrant⟩ (1 - n)

end

end WantedExt.AlgebraicGeometry.RelativeCalabiYauFoundationsWanted
