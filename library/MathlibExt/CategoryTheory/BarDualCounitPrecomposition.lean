/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.CategoryTheory.DGBimodulePushforwardModels
import MathlibExt.CategoryTheory.DGModuleCone

/-!
# Precomposition by the bar counit

For a DG functor over a field, precomposition by the given bar counit acts on the
Hom complexes into the swapped representables. The resulting module morphism
lifts to the supplied cofibrant replacements, with strict equality after augmentation.
-/

namespace WantedExt.AlgebraicGeometry.RelativeCalabiYauFoundationsWanted

open CategoryTheory Opposite
open CategoryTheory.MonoidalCategory
open MathlibExt.DGSource
open MathlibExt.CategoryTheory.DGModelContracts
open MathlibExt.CategoryTheory.DGQuasiFunctorModels
open MathlibExt.CategoryTheory.DGScalarExtensionModels
open MathlibExt.CategoryTheory.DGBimoduleEnvelopingModels
open MathlibExt.CategoryTheory.DGBarDiagonalModels
open MathlibExt.CategoryTheory.DGCalabiYauMapModels
open MathlibExt.CategoryTheory.DGModuleConeShiftModels
open MathlibExt.CategoryTheory.DGBimodulePushforwardModels
open CochainComplex.HomComplex

universe u

set_option backward.isDefEq.respectTransparency false in
/-- The actual dual counit is normalized by Hom precomposition on every representable. -/
public noncomputable def dg_dual_counit (k : Type u) [Field k] (A B : DGCat k) (f : A ⟶ B)
    (T : EnvelopingMap f) (R : RestrictionModel T.functor) (L : ExtensionModel T.functor R)
    (DA : EnvelopingModuleModel (diagonal A)) (DB : EnvelopingModuleModel (diagonal B))
    (FA : FreeDiagonalSystem A) (FB : FreeDiagonalSystem B)
    (PA : BarDiagonalModel DA FA) (PB : BarDiagonalModel DB FB)
    (F : BarRestrictionMapModel f T R PA PB) (c : BarCounitModel L F)
    (IB : InverseDualModel PB) (J : ModuleLeftDualModel B (pushedDiagonal L PA)) :
    DualCounitModel L c IB J := by
  let I := InverseDualModel.toModuleLeftDual IB
  let V (x : B) (y : Bᵒᵖ) := (dgYoneda k (C := enveloping B B)).obj (op y.unop, x)
  let component (x : B) (y : Bᵒᵖ) :=
    (I.valueIso x y).hom ≫ homPrecompose c.map (V x y) ≫ (J.valueIso x y).inv
  have precompose_apply (W : RightModule k (enveloping B B)) (r : ℤ) (v : DGHom k r PB.module W) :
      ((homPrecompose c.map W).f r).hom v = dgComp k (moduleCycle c.map) v (zero_add r) := by
    have h := eHomWhiskerRight_f_apply k
      (dgClosedHomOf k (moduleCycle c.map) (DGFunctor.homEquivDGCycles k _ _ c.map).property)
      (ForgetEnrichment.of (Cochains k) W) r v
    rw [dgClosedHom_dgClosedHomOf] at h
    rw [homPrecompose, tensorHom_id]
    exact h
  have component_eq (x : B) (y : Bᵒᵖ) (r : ℤ) :
      (component x y).f r ≫ (J.valueIso x y).hom.f r =
        (I.valueIso x y).hom.f r ≫ (homPrecompose c.map (V x y)).f r := by
    rw [← HomologicalComplex.comp_f]
    simp only [component, Category.assoc, Iso.inv_hom_id, Category.comp_id,
      HomologicalComplex.comp_f]
  have natural (x x' : B) (y y' : Bᵒᵖ) (p : ℤ)
      (a : DGHom k p (moduleIndex B B x y) (moduleIndex B B x' y')) :
      dgComp k (I.module.toEnrichedFunctor.dgMap p a)
          (Cochain.ofHom (component x' y') : DGHom k 0 _ _) (add_zero p) =
        dgComp k (Cochain.ofHom (component x y) : DGHom k 0 _ _)
          (J.module.toEnrichedFunctor.dgMap p a) (zero_add p) := by
    apply Cochain.ext
    intro r s h
    rw [dgComp_v k _ _ _ r s s h (add_zero s), dgComp_v k _ _ _ r r s (add_zero r) h]
    simp only [mul_zero, zero_mul, Int.negOnePow_zero, one_smul, Cochain.ofHom_v]
    rw [← cancel_mono ((J.valueIso x' y').hom.f s), Category.assoc, component_eq]
    ext v
    simp only [ModuleCat.comp_apply, I.action_eq, J.action_eq]
    rw [← ModuleCat.comp_apply ((component x y).f r), component_eq, ModuleCat.comp_apply]
    -- Both dual actions postcompose by the same Yoneda arrow with sign (-1)^(r p).
    let u := (dgYoneda k (C := enveloping B B)).dgMap p ((inverseDualIndexHom B x x' y y').f p a)
    have action (M : DGDerivedModules k (enveloping B B)) :
        moduleDualAction B M x x' y y' p a = dgPostcomp k (op M.obj) p u := by
      unfold moduleDualAction cochainCorepresentable
      rw [EnrichedFunctor.dgMap_apply]
      rfl
    rw [action, action]
    let z := ((I.valueIso x y).hom.f r).hom v
    change ((homPrecompose c.map (V x' y')).f s).hom
        (((dgPostcomp k (op PB.module) p u : Cochain _ _ p).v r s h).hom z) =
      ((dgPostcomp k (op (pushedDiagonal L PA).obj) p u : Cochain _ _ p).v r s h).hom
        (((homPrecompose c.map (V x y)).f r).hom z)
    rw [precompose_apply, precompose_apply, dgPostcomp_v, dgPostcomp_v,
      dgComp_units_smul, dgComp_assoc k (moduleCycle c.map) z u (zero_add r) h
        (by omega : 0 + r + p = s)]
  let t : I.module ⟶ J.module :=
    DGNatTrans.ofDGApp
      (fun z => Cochain.ofHom (component z.unop.1.unop (op z.unop.2)))
      (fun z => by rw [mem_dgCycles, dgDifferential_linearHomComplex, δ_ofHom])
      (fun {z z'} p a => natural z.unop.1.unop z'.unop.1.unop (op z.unop.2) (op z'.unop.2) p a)
  have ht (x : B) (y : Bᵒᵖ) (r : ℤ) :
      (moduleComponent t (moduleIndex B B x y)).f r = (component x y).f r := by
    unfold t
    rw [moduleComponent_f, DGNatTrans.dgApp_ofDGApp]
    rfl
  -- Lift the augmented map through the given trivial fibration.
  let lift := I.replacement.cofibrant _ _ _ J.replacement.trivialFibration
    (I.replacement.augmentation ≫ t)
  refine ⟨lift.choose, ?_⟩
  intro x y r
  have hm := congrArg (fun u => (moduleComponent u (moduleIndex B B x y)).f r) lift.choose_spec
  rw [moduleComponent_comp, moduleComponent_comp, HomologicalComplex.comp_f,
    HomologicalComplex.comp_f, ht] at hm
  rw [← Category.assoc, hm, Category.assoc, component_eq]
  rfl

end WantedExt.AlgebraicGeometry.RelativeCalabiYauFoundationsWanted
