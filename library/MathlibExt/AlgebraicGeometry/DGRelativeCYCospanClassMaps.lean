/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.CategoryTheory.DGRelativeCYBoundaryCoefficients
public import MathlibExt.CategoryTheory.DGRelativeConeClassOperators

/-!
# Class maps for a relative Calabi–Yau cospan

Apply the two cone operators to the boundary and corrected primitive of
each relative class. The right class also needs a negated copy for the
conversion to the sum cone. The three exterior projections use the
original compatible class, with a minus sign on the shared coefficient.
-/

public noncomputable section

namespace WantedExt.AlgebraicGeometry.DGRelativeCYDiagramLedgerWanted

open CategoryTheory
open MathlibExt.DGSource
open MathlibExt.CategoryTheory.DGModelContracts
open MathlibExt.CategoryTheory.DGQuasiFunctorModels
open MathlibExt.CategoryTheory.DGBimoduleEnvelopingModels
open MathlibExt.CategoryTheory.DGModuleConeShiftModels
open MathlibExt.CategoryTheory.DGModuleUniversalConeModels
open MathlibExt.CategoryTheory.DGRelativeCalabiYauModels
open MathlibExt.CategoryTheory.DGRelativeCYDiagramLedger
open MathlibExt.CategoryTheory.DGRelativeCYCospanGluing
open MathlibExt.CategoryTheory.DGMoritaCospanModels
open MathlibExt.CategoryTheory.DGCoherentIndexModels
open MathlibExt.CategoryTheory.CosimplicialDGMappingModels
open MathlibExt.Algebra.Homology.DGCategoryTraceModels

universe u

set_option backward.isDefEq.respectTransparency false

section

variable {k : Type u} [Field k] {C : DGCat k} {M N V : RightModule k C} {j : ℤ}

/-- Specialize `eHomWhiskerRight_f_apply` to the cycle of a module map. -/
private theorem precompose_apply (f : M ⟶ N) (w : DGHom k j N V) :
    (homPrecompose f V).f j w = dgComp k (moduleCycle f) w (zero_add j) := by
  have h := eHomWhiskerRight_f_apply k
    (dgClosedHomOf k (moduleCycle f) (DGFunctor.homEquivDGCycles k M N f).property)
    (ForgetEnrichment.of (Cochains k) V) j w
  rw [dgClosedHom_dgClosedHomOf] at h
  rw [homPrecompose, MonoidalCategory.tensorHom_id]
  exact h

/-- Specialize `eHomWhiskerLeft_f_apply` to the cycle of a module map. -/
private theorem postcompose_apply (f : N ⟶ V) (w : DGHom k j M N) :
    (homPostcompose M f).f j w = dgComp k w (moduleCycle f) (add_zero j) := by
  have h := eHomWhiskerLeft_f_apply k (ForgetEnrichment.of (Cochains k) M)
    (dgClosedHomOf k (moduleCycle f) (DGFunctor.homEquivDGCycles k N V f).property) j w
  rw [dgClosedHom_dgClosedHomOf] at h
  rw [homPostcompose, MonoidalCategory.id_tensorHom]
  exact h

variable {w : DGHom k j M N} {hw : dgDifferential k j w = 0} {S : ModuleShiftModel N j}

/-- Write `ShiftedModuleMapModel.component_eq` at any equal target index. -/
private theorem shifted_component (u : ShiftedModuleMapModel j w hw S) (x : Cᵒᵖ)
    (r s : ℤ) (e : r + j = s) :
    (moduleComponent u.map x).f r ≫ (S.valueIso x).hom.f r ≫
      ((N.toEnrichedFunctor.obj x).shiftFunctorObjXIso j r s e.symm).hom =
      (DGFunctor.dgApp k j x w : CochainComplex.HomComplex.Cochain _ _ j).v r s e := by
  subst s
  exact u.component_eq x r

/-- Postcompose `ShiftedModuleMapModel.component_eq` with a shifted comparison map. -/
private theorem shifted_comparison (u : ShiftedModuleMapModel j w hw S) (x : Cᵒᵖ)
    {K : Cochains k} (p : N.toEnrichedFunctor.obj x ⟶ K) (r s : ℤ) (e : r + j = s) :
    (moduleComponent u.map x).f r ≫ (S.valueIso x).hom.f r ≫
      (p⟦j⟧').f r ≫ (K.shiftFunctorObjXIso j r s e.symm).hom =
      (DGFunctor.dgApp k j x w : CochainComplex.HomComplex.Cochain _ _ j).v r s e ≫ p.f s := by
  rw [← shifted_component u x r s e, Category.assoc, Category.assoc]
  subst s
  simp [CochainComplex.shiftFunctorObjXIso, CochainComplex.shiftFunctor_map_f']

end

set_option maxHeartbeats 3200000 in
-- The assembly compares the specified shifts on the three dependent cone contexts.
/-- Class-induced matrices and signed boundary maps are constructed without nondegeneracy inputs. -/
@[nolint defsWithUnderscore]
def relative_cy_cospan_class_maps (k : Type u) [Field k] (P : Cospan (k := k))
    (S : NegativeTraceSystem k) (n : ℤ) (D : ModuleData P S n) (T : CyclicData D)
    (a : CyclicData.Compatible (P := P) (S := S) (n := n)) : CospanClassMaps T a := by
  -- The three functors use their own cone and shift models.
  have classes :
      Nonempty (RelativeCYMapModel D.left n (T.leftClass a) D.leftCone) ∧
      Nonempty (RelativeCYMapModel D.right n (T.rightClass a) D.rightCone) ∧
      Nonempty (RelativeCYMapModel D.outer n (T.outerClass a) D.outerCone) := by
    refine ⟨?_, ?_, ?_⟩
    case' refine_1 =>
      let F := D.left
      let c := T.leftClass a
      let Q := D.leftCone
    case' refine_2 =>
      let F := D.right
      let c := T.rightClass a
      let Q := D.rightCone
    case' refine_3 =>
      let F := D.outer
      let c := T.outerClass a
      let Q := D.outerCone
    all_goals
      obtain ⟨b, h, hb, eb, eh, dh⟩ :=
        MathlibExt.CategoryTheory.DGRelativeCYBoundaryCoefficients.exists_coefficients F c
      let t := MathlibExt.CategoryTheory.DGBimodulePushforwardModels.phiMiddle
        F.induction F.dualBaseChange
      let m := t.f (1 - n) b
      have hm : dgDifferential k (1 - n) m = 0 := by
        change (dgHomComplex k _ _).d _ _ (t.f _ b) = 0
        rw [← ModuleCat.comp_apply, t.comm, ModuleCat.comp_apply,
          show (dgHomComplex k _ _).d _ _ b = 0 from hb, map_zero]
      let u := dgComp k (moduleCycle F.dualCounit.map) m (zero_add _)
      let v := dgComp k m (moduleCycle F.counit.map) (add_zero _)
      have hp : dgDifferential k 0 (moduleCycle F.dualCounit.map) = 0 :=
        (mem_dgCycles k).mp (DGFunctor.homEquivDGCycles k _ _ F.dualCounit.map).property
      have hq : dgDifferential k 0 (moduleCycle F.counit.map) = 0 :=
        (mem_dgCycles k).mp (DGFunctor.homEquivDGCycles k _ _ F.counit.map).property
      have hu : dgDifferential k (1 - n) u = 0 := by
        unfold u
        rw [dgDifferential_dgComp, hp, hm, zero_dgComp, dgComp_zero,
          smul_zero, add_zero]
      have hv : dgDifferential k (1 - n) v = 0 := by
        unfold v
        rw [dgDifferential_dgComp, hm, zero_dgComp, zero_add]
        erw [hq]
        rw [dgComp_zero, smul_zero]
      have dh_original := dh
      simp only [MathlibExt.CategoryTheory.DGBimodulePushforwardModels.phiTransfer,
        HomologicalComplex.comp_f, ModuleCat.comp_apply, postcompose_apply, precompose_apply] at dh
      obtain ⟨l, hl, el⟩ :=
        MathlibExt.CategoryTheory.DGRelativeConeClassOperators.exists_lift
          Q.coneCounit.toModuleConeModel (by omega) u h hu dh
      rw [dgComp_assoc k (moduleCycle F.dualCounit.map) m (moduleCycle F.counit.map)
        (zero_add _) (add_zero _) (show 0 + (1 - n) + 0 = 1 - n by omega)] at dh
      obtain ⟨r, hr, er⟩ :=
        MathlibExt.CategoryTheory.DGRelativeConeClassOperators.exists_desc
          F Q.coneDual.toModuleConeModel (by omega) v h hv dh
      let mid :=
        WantedExt.AlgebraicGeometry.RelativeCalabiYauFoundationsWanted.shifted_dg_module_map
          k _ _ _ _ m hm Q.middleShift.toModuleShiftModel
      let left :=
        WantedExt.AlgebraicGeometry.RelativeCalabiYauFoundationsWanted.shifted_dg_module_map
          k _ _ _ _ l hl Q.leftShift.toModuleShiftModel
      let right :=
        WantedExt.AlgebraicGeometry.RelativeCalabiYauFoundationsWanted.shifted_dg_module_map
          k _ _ _ _ r hr Q.rightShift.toModuleShiftModel
      refine ⟨⟨b, hb, eb, h, eh, dh_original, mid.map, ?_, left.map, ?_, right.map, ?_⟩⟩
      · intro x y d
        exact shifted_component mid (moduleIndex _ _ x y) d (d + 1 - n) (by omega)
      · intro x y d
        let z := moduleIndex _ _ x y
        exact (shifted_comparison left z (Q.coneCounit.valueIso z).hom d (d - n)
          (by omega)).trans (el z d (d - n) (by omega))
      · intro x y d
        let z := moduleIndex _ _ x y
        refine (shifted_component right z d (d + 1 - n) (by omega)).trans ?_
        simpa only [Int.negOnePow_neg] using er z d (d + 1 - n) (by omega)
  -- Project from X and Y before the sum-cone conversion. Only the B projection negates.
  let right := Classical.choice classes.2.1
  let x := a ≫ MathlibExt.Algebra.Homology.RelativeCyclicGluing.sourceProjectionX
    (S.map P.e).map (S.map P.f).map (S.map P.g).map (S.map P.h).map
  let y := a ≫ MathlibExt.Algebra.Homology.RelativeCyclicGluing.sourceProjectionY
    (S.map P.e).map (S.map P.f).map (S.map P.g).map (S.map P.h).map
  refine ⟨Classical.choice classes.1, right, ?_,
    Classical.choice classes.2.2,
    MathlibExt.CategoryTheory.DGRelativeCYBoundaryCoefficients.projectedBoundary
      D.DA D.shiftedA x Limits.biprod.fst,
    MathlibExt.CategoryTheory.DGRelativeCYBoundaryCoefficients.projectedBoundary
      D.DB D.shiftedB x (-Limits.biprod.snd),
    MathlibExt.CategoryTheory.DGRelativeCYBoundaryCoefficients.projectedBoundary
      D.DC D.shiftedC y Limits.biprod.snd⟩
  -- The sum-cone convention separately negates both cochains and all three right maps.
  have negComponent {E : DGCat k} {M N : RightModule k E} (p : M ⟶ N) (z : Eᵒᵖ) (d : ℤ) :
      (moduleComponent (negatedModuleMap p) z).f d = -(moduleComponent p z).f d := by
    simp only [moduleComponent_f, DGNatTrans.dgApp_eq_dgClosedHom,
      ← DGFunctor.dgApp_homEquivDGCycles_apply, negatedModuleMap, Equiv.apply_symm_apply,
      Submodule.coe_neg, map_neg]
    exact CochainComplex.HomComplex.Cochain.neg_v _ _ _ _
  have e (w : _) : relativeBoundaryValue (-(T.rightClass a)) w =
      -relativeBoundaryValue (T.rightClass a) w := by
    unfold relativeBoundaryValue
    rw [HomologicalComplex.neg_f_apply,
      show (-(T.rightClass a).f (-n)) w = -((T.rightClass a).f (-n) w) from rfl,
      map_neg, map_neg]
  refine ⟨⟨-right.boundary, ?_, ?_, -right.nullhomotopy, ?_, ?_,
    negatedModuleMap right.middle, ?_, negatedModuleMap right.left, ?_,
    negatedModuleMap right.right, ?_⟩, rfl, rfl, rfl, rfl, rfl⟩
  · rw [map_neg, right.boundary_closed, neg_zero]
  · intro w
    rw [e, map_neg, map_neg, right.boundary_eq, smul_neg]
  · intro w
    have i : relativeInteriorValue (-(T.rightClass a)) w =
        -relativeInteriorValue (T.rightClass a) w := by
      unfold relativeInteriorValue
      rw [HomologicalComplex.neg_f_apply]
      exact map_neg _ _
    rw [e, i, map_neg, map_neg, map_neg, map_neg, ← neg_add, right.nullhomotopy_eq, smul_neg]
  · rw [map_neg, right.nullhomotopy_boundary, map_neg, map_neg]
  · intro b c d
    rw [negComponent, Preadditive.neg_comp, right.middle_eq, map_neg, map_neg,
      CochainComplex.HomComplex.Cochain.neg_v]
  · intro b c d
    rw [negComponent, Preadditive.neg_comp, right.left_eq]
    simp only [map_neg, dgComp_neg]
    rw [CochainComplex.HomComplex.Cochain.neg_v, CochainComplex.HomComplex.Cochain.neg_v,
      Preadditive.neg_comp, Preadditive.neg_comp, neg_add]
  · intro b c d
    rw [negComponent, Preadditive.neg_comp, right.right_eq]
    simp only [map_neg, neg_dgComp]
    rw [CochainComplex.HomComplex.Cochain.neg_v, CochainComplex.HomComplex.Cochain.neg_v,
      smul_neg, Preadditive.comp_neg, Preadditive.comp_neg,
      ← neg_add, Preadditive.comp_neg]

end WantedExt.AlgebraicGeometry.DGRelativeCYDiagramLedgerWanted
