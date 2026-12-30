/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.CategoryTheory.DGRelativeCYDiagramLedger
public import MathlibExt.CategoryTheory.DGModuleCone

/-!
# The duals of the two split projections

Precomposition on the swapped representables respects the full homogeneous
actions of the chosen left duals. Lift the resulting two maps against the
augmentation of the common target replacement.
-/

public noncomputable section

open CategoryTheory MonoidalCategory Opposite CochainComplex.HomComplex
open MathlibExt.DGSource MathlibExt.CategoryTheory.DGModelContracts
open MathlibExt.CategoryTheory.DGQuasiFunctorModels
open MathlibExt.CategoryTheory.DGBimoduleEnvelopingModels
open MathlibExt.CategoryTheory.DGModuleConeShiftModels
open MathlibExt.CategoryTheory.DGCalabiYauMapModels
open MathlibExt.CategoryTheory.DGBimodulePushforwardModels
open MathlibExt.CategoryTheory.DGMoritaCospanModels
open MathlibExt.CategoryTheory.DGInductionSplittingModels
open MathlibExt.CategoryTheory.DGRelativeCalabiYauModels
open MathlibExt.CategoryTheory.DGRelativeCYDiagramLedger
open MathlibExt.Algebra.Homology.DGCategoryTraceModels

namespace MathlibExt.CategoryTheory.DGSplitProjectionDual

universe u
variable {k : Type u} [Field k]

set_option backward.isDefEq.respectTransparency false

section

variable {X : DGCat k} {M N : DGDerivedModules k (enveloping X X)} (c : M.obj ⟶ N.obj)
    (J : ModuleLeftDualModel X M) (I : ModuleLeftDualModel X N)

private def component (x : X) (y : Xᵒᵖ) :
    I.module.toEnrichedFunctor.obj (moduleIndex X X x y) ⟶
      J.module.toEnrichedFunctor.obj (moduleIndex X X x y) :=
  (I.valueIso x y).hom ≫ homPrecompose c ((dgYoneda k (C := enveloping X X)).obj
    (op y.unop, x)) ≫ (J.valueIso x y).inv

private theorem component_eq (x : X) (y : Xᵒᵖ) (r : ℤ) :
    (component c J I x y).f r ≫ (J.valueIso x y).hom.f r =
      (I.valueIso x y).hom.f r ≫
        (homPrecompose c ((dgYoneda k (C := enveloping X X)).obj (op y.unop, x))).f r := by
  rw [component, ← HomologicalComplex.comp_f, Category.assoc, Category.assoc,
    Iso.inv_hom_id, Category.comp_id, HomologicalComplex.comp_f]

set_option maxHeartbeats 800000 in
-- Expand the enriched compositions on the two swapped representables.
private theorem component_natural (x x' : X) (y y' : Xᵒᵖ) (p r s : ℤ) (h : r + p = s)
    (a : DGHom k p (moduleIndex X X x y) (moduleIndex X X x' y')) :
    (I.module.toEnrichedFunctor.dgMap p a : Cochain _ _ p).v r s h ≫
      (component c J I x' y').f s =
    (component c J I x y).f r ≫
      (J.module.toEnrichedFunctor.dgMap p a : Cochain _ _ p).v r s h := by
  have pre (W : RightModule k (enveloping X X)) (i : ℤ) (w : DGHom k i N.obj W) :
      ((homPrecompose c W).f i).hom w = dgComp k (moduleCycle c) w (zero_add i) := by
    have hpre := eHomWhiskerRight_f_apply k
      (dgClosedHomOf k (moduleCycle c) (DGFunctor.homEquivDGCycles k M.obj N.obj c).property)
      (ForgetEnrichment.of (Cochains k) W) i w
    rw [dgClosedHom_dgClosedHomOf] at hpre
    rw [homPrecompose, tensorHom_id]
    exact hpre
  rw [← cancel_mono ((J.valueIso x' y').hom.f s), Category.assoc, component_eq]
  apply ConcreteCategory.hom_ext
  intro z
  simp only [ModuleCat.comp_apply, I.action_eq, J.action_eq]
  rw [← ModuleCat.comp_apply ((component c J I x y).f r) ((J.valueIso x y).hom.f r),
    component_eq, ModuleCat.comp_apply]
  let u := (dgYoneda k (C := enveloping X X)).dgMap p
    ((inverseDualIndexHom X x x' y y').f p a)
  let w := (I.valueIso x y).hom.f r z
  have post (V W W' : RightModule k (enveloping X X)) (b : DGHom k p W W')
      (t : DGHom k r V W) :
      (((cochainCorepresentable V).dgMap p b : Cochain _ _ p).v r s h) t =
        (r * p).negOnePow • dgComp k t b h := by
    unfold cochainCorepresentable
    rw [EnrichedFunctor.dgMap_ofDGMap]
    · exact dgPostcomp_v k V b r s h t
    · exact fun _ f => dgPostcomp_dgDifferential k (op V) f
    · exact fun a b h => dgPostcomp_dgComp k (op V) a b h
  have commute (W W' : RightModule k (enveloping X X)) (b : DGHom k p W W')
      (t : DGHom k r N.obj W) :
      ((homPrecompose c W').f s).hom
        ((((cochainCorepresentable N.obj).dgMap p b : Cochain _ _ p).v r s h) t) =
      (((cochainCorepresentable M.obj).dgMap p b : Cochain _ _ p).v r s h)
        (((homPrecompose c W).f r).hom t) := by
    rw [post, post, pre, pre, dgComp_units_smul,
      dgComp_assoc k (moduleCycle c) t b (zero_add _) h (by omega)]
  exact commute _ _ u w

set_option maxHeartbeats 900000 in
-- Reindex the two module actions on the opposite enveloping category.
private theorem exists_raw_projection :
    ∃ t : I.module ⟶ J.module, ∀ (x : X) (y : Xᵒᵖ),
      moduleComponent t (moduleIndex X X x y) = component c J I x y := by
  let η (z : (enveloping X X).carrierᵒᵖ) :
      DGHom k 0 (I.module.toEnrichedFunctor.obj z) (J.module.toEnrichedFunctor.obj z) :=
    Cochain.ofHom (component c J I z.unop.1.unop (op z.unop.2))
  have natural {z z' : (enveloping X X).carrierᵒᵖ} (p : ℤ) (a : DGHom k p z z') :
      dgComp k (I.module.toEnrichedFunctor.dgMap p a) (η z') (add_zero p) =
        dgComp k (η z) (J.module.toEnrichedFunctor.dgMap p a) (zero_add p) := by
    refine Cochain.ext _ _ fun r s hrs => ?_
    rw [dgComp_v k _ _ _ r s s hrs (add_zero _), dgComp_v k _ _ _ r r s (add_zero _) hrs]
    simp only [η, mul_zero, zero_mul, Int.negOnePow_zero, one_smul, Cochain.ofHom_v]
    exact component_natural c J I z.unop.1.unop z'.unop.1.unop (op z.unop.2) (op z'.unop.2)
      p r s hrs a
  refine ⟨DGNatTrans.ofDGApp η
    (fun _ => (mem_dgCycles k).2
      ((dgDifferential_linearHomComplex k 0 _).trans (δ_ofHom _))) natural, fun x y => ?_⟩
  ext1 r
  rw [moduleComponent_f, DGNatTrans.dgApp_ofDGApp _ _ (fun {_ _} => natural)]
  exact Cochain.ofHom_v _ _

end

/-- For a coproduct split context over a field with the chosen bar diagonals,
inductions and replacement duals, both split projections have lifts on dual
replacements normalized by precomposition at every object pair and degree. -/
theorem exists_dual_projections {A B X : DGCat k} {S : NegativeTraceSystem k}
    {P : DGCoproductModel A B} {f : A ⟶ X} {g : B ⟶ X} {U : CoproductFunctorModel P f g}
    {DA : CYCategoryData S A} {DB : CYCategoryData S B}
    {DP : CYCategoryData S P.category} {DX : CYCategoryData S X}
    {E : RelativeCYContext S f DA DX} {F : RelativeCYContext S g DB DX}
    {EF : RelativeCYContext S U.functor DP DX}
    (K : CoproductSplitContext P f g U DA DB DP DX E F EF) :
    Nonempty (ModuleDualMapModel (pushedDiagonal EF.induction DP.bar)
      (pushedDiagonal E.induction DA.bar) K.projectionA EF.dualPush E.dualPush) ∧
    Nonempty (ModuleDualMapModel (pushedDiagonal EF.induction DP.bar)
      (pushedDiagonal F.induction DB.bar) K.projectionB EF.dualPush F.dualPush) := by
  constructor
  case' left =>
    let I := E.dualPush
    let c := K.projectionA
  case' right =>
    let I := F.dualPush
    let c := K.projectionB
  all_goals
    let J := EF.dualPush
    obtain ⟨t, ht⟩ := exists_raw_projection c J I
    obtain ⟨b, hb⟩ := I.replacement.cofibrant _ _ _ J.replacement.trivialFibration
      (I.replacement.augmentation ≫ t)
    refine ⟨⟨b, fun x y r => ?_⟩⟩
    have hm := congrArg (fun u => (moduleComponent u (moduleIndex X X x y)).f r) hb
    rw [moduleComponent_comp, moduleComponent_comp, ht,
      HomologicalComplex.comp_f, HomologicalComplex.comp_f] at hm
    rw [← Category.assoc, hm, Category.assoc, component_eq]

end MathlibExt.CategoryTheory.DGSplitProjectionDual
