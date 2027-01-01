/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.CategoryTheory.DGInductionSplittingModels

/-!
# The left dual of a DG module map

For a morphism of cofibrant enveloping modules, the map between the chosen replacements of
its left duals induces precomposition on the Hom complexes into the swapped representables.
-/

open CategoryTheory Opposite CochainComplex.HomComplex
open MathlibExt.DGSource
open MathlibExt.CategoryTheory.DGModelContracts
open MathlibExt.CategoryTheory.DGQuasiFunctorModels
open MathlibExt.CategoryTheory.DGBimoduleEnvelopingModels
open MathlibExt.CategoryTheory.DGModuleConeShiftModels
open MathlibExt.CategoryTheory.DGBimodulePushforwardModels
open MathlibExt.CategoryTheory.DGInductionSplittingModels

universe u

noncomputable section

variable {k : Type u} [Field k] {C : DGCat k}

private theorem precompose_comm {A B V W : RightModule k C} (f : A ⟶ B)
    {p r s : ℤ} (a : DGHom k p V W) (h : r + p = s) (v : DGHom k r B V) :
    (homPrecompose f W).f s
        (((cochainCorepresentable B).dgMap p a : Cochain _ _ p).v r s h v) =
      ((cochainCorepresentable A).dgMap p a : Cochain _ _ p).v r s h
        ((homPrecompose f V).f r v) := by
  have pre (X : RightModule k C) (i : ℤ) (g : DGHom k i B X) :
      (homPrecompose f X).f i g = dgComp k (moduleCycle f) g (zero_add i) := by
    rw [homPrecompose, MonoidalCategory.tensorHom_id]
    have e := eHomWhiskerRight_f_apply k
      (dgClosedHomOf k (moduleCycle f) (DGFunctor.homEquivDGCycles k A B f).property)
      (ForgetEnrichment.of (Cochains k) X) i g
    erw [dgClosedHom_dgClosedHomOf] at e
    exact e
  have post (X : RightModule k C) (g : DGHom k r X V) :
      ((cochainCorepresentable X).dgMap p a : Cochain _ _ p).v r s h g =
        (r * p).negOnePow • dgComp k g a h := by
    unfold cochainCorepresentable
    erw [EnrichedFunctor.dgMap_ofDGMap]
    · exact dgPostcomp_v k X a r s h g
    · exact fun _ b ↦ dgPostcomp_dgDifferential k (op X) b
    · exact fun b c e ↦ dgPostcomp_dgComp k (op X) b c e
  erw [pre W, pre V, post A, post B, dgComp_units_smul]
  exact congrArg ((r * p).negOnePow • ·)
    (dgComp_assoc k (moduleCycle f) v a (zero_add r) h (by rw [zero_add, h])).symm

variable {M N : DGDerivedModules k (enveloping C C)} (f : M.obj ⟶ N.obj)
  (DM : ModuleLeftDualModel C M) (DN : ModuleLeftDualModel C N)

private def dualComponent (z : (enveloping C C)ᵒᵖ) :
    DN.module.toEnrichedFunctor.obj z ⟶ DM.module.toEnrichedFunctor.obj z :=
  (DN.valueIso z.unop.1.unop (op z.unop.2)).hom ≫
    homPrecompose f ((dgYoneda k (C := enveloping C C)).obj (op z.unop.2, z.unop.1.unop)) ≫
    (DM.valueIso z.unop.1.unop (op z.unop.2)).inv

private theorem dualComponent_hom (x : C) (y : Cᵒᵖ) :
    dualComponent f DM DN (moduleIndex C C x y) ≫ (DM.valueIso x y).hom =
      (DN.valueIso x y).hom ≫ homPrecompose f ((dgYoneda k (C := enveloping C C)).obj
        (op y.unop, x)) := by
  unfold dualComponent
  erw [Category.assoc, Category.assoc, Iso.inv_hom_id, Category.comp_id]
  rfl

private theorem dualComponent_naturality {z z' : (enveloping C C)ᵒᵖ} (p : ℤ)
    (a : DGHom k p z z') :
    dgComp k (DN.module.toEnrichedFunctor.dgMap p a)
        (Cochain.ofHom (dualComponent f DM DN z') : DGHom k 0 _ _) (add_zero p) =
      dgComp k (Cochain.ofHom (dualComponent f DM DN z) : DGHom k 0 _ _)
        (DM.module.toEnrichedFunctor.dgMap p a) (zero_add p) := by
  refine Cochain.ext _ _ fun r s h ↦ ?_
  rw [dgComp_v k _ _ _ r s s h (add_zero s), dgComp_v k _ _ _ r r s (add_zero r) h]
  simp only [mul_zero, zero_mul, Int.negOnePow_zero, one_smul, Cochain.ofHom_v]
  let x := z.unop.1.unop
  let y := op z.unop.2
  let x' := z'.unop.1.unop
  let y' := op z'.unop.2
  have eval (u : C) (w : Cᵒᵖ) (i : ℤ)
      (v : (DN.module.toEnrichedFunctor.obj (moduleIndex C C u w)).X i) :
      (DM.valueIso u w).hom.f i ((dualComponent f DM DN (moduleIndex C C u w)).f i v) =
        (homPrecompose f ((dgYoneda k (C := enveloping C C)).obj (op w.unop, u))).f i
          ((DN.valueIso u w).hom.f i v) :=
    DFunLike.congr_fun (congrArg ModuleCat.Hom.hom
      (HomologicalComplex.congr_hom (dualComponent_hom f DM DN u w) i)) v
  apply (cancel_mono ((DM.valueIso x' y').hom.f s)).mp
  apply ConcreteCategory.hom_ext
  intro v
  erw [ConcreteCategory.comp_apply, ConcreteCategory.comp_apply, ConcreteCategory.comp_apply,
    ConcreteCategory.comp_apply]
  erw [eval x' y', DN.action_eq x x' y y' p r s h a, DM.action_eq x x' y y' p r s h a,
    eval x y]
  exact precompose_comm f _ h _

private def dualMap : DN.module ⟶ DM.module :=
  DGNatTrans.ofDGApp (fun z ↦ Cochain.ofHom (dualComponent f DM DN z))
    (fun _ ↦ (mem_dgCycles k).2 ((dgDifferential_linearHomComplex k 0 _).trans (δ_ofHom _)))
    (dualComponent_naturality f DM DN)

namespace WantedExt.AlgebraicGeometry.DGInductionDiagramFoundationsWanted

/-- The actual left dual map is representable Hom precomposition. -/
public noncomputable def dg_module_dual_map (k : Type u) [Field k] (C : DGCat k)
    (M N : DGDerivedModules k (enveloping C C)) (f : M.obj ⟶ N.obj)
    (DM : ModuleLeftDualModel C M) (DN : ModuleLeftDualModel C N) :
    ModuleDualMapModel M N f DM DN := by
  let lift := DN.replacement.cofibrant _ _ DM.replacement.augmentation
    DM.replacement.trivialFibration (DN.replacement.augmentation ≫ dualMap f DM DN)
  refine ⟨lift.choose, fun x y r ↦ ?_⟩
  have hc : moduleComponent (dualMap f DM DN) (moduleIndex C C x y) =
      dualComponent f DM DN (moduleIndex C C x y) := by
    ext1 i
    change ((dualMap f DM DN).dgApp _ : Cochain _ _ 0).v i i _ = _
    rw [dualMap, DGNatTrans.dgApp_ofDGApp, Cochain.ofHom_v]
  rw [← Category.assoc, ← HomologicalComplex.comp_f, ← moduleComponent_comp,
    lift.choose_spec, moduleComponent_comp, hc, ← HomologicalComplex.comp_f,
    Category.assoc, dualComponent_hom]
  rfl

end WantedExt.AlgebraicGeometry.DGInductionDiagramFoundationsWanted
