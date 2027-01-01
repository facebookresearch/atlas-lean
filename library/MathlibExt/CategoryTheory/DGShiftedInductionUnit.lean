/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.CategoryTheory.DGInductionCoherenceModels
import MathlibExt.CategoryTheory.DGModuleConeShiftModelsShiftMap

/-!
# The shifted unit of induction along a DG functor

For a DG functor `f : A ⟶ B` over a field, let `R` be the restriction of right DG modules along the
enveloping map of `f`, and `L` the induction of cofibrant modules left adjoint to it. For a
cofibrant module `M` and an integer `n`, this module constructs the shift by `n` of the unit
`M ⟶ R (L M)` as a map of right DG modules, from a given shift model of `M` to the restriction of
a given shift model of `L M`. At every object, its component in degree `r` is the component of the
unit in degree `r + n`, up to the value isomorphisms of the two shift models and of the restriction.
-/

open CategoryTheory Opposite
open CochainComplex.HomComplex
open MathlibExt.DGSource
open MathlibExt.CategoryTheory.DGModelContracts
open MathlibExt.CategoryTheory.DGQuasiFunctorModels
open MathlibExt.CategoryTheory.DGScalarExtensionModels
open MathlibExt.CategoryTheory.DGBimoduleEnvelopingModels
open MathlibExt.CategoryTheory.DGModuleConeShiftModels
open MathlibExt.CategoryTheory.DGBimodulePushforwardModels
open MathlibExt.CategoryTheory.DGInductionCoherenceModels

universe u

namespace WantedExt.AlgebraicGeometry.DGInductionDiagramFoundationsWanted

section

variable {k : Type u} [Field k] {C D : DGCat k} (F : C ⟶ D) {M P Q : RightModule k C}
  {N : RightModule k D} {n : ℤ}

/-- Restriction along a DG functor takes a shift model to a shift model of the restriction. -/
private noncomputable def restrictShift (S : ModuleShiftModel N n) :
    ModuleShiftModel (restrictModule F N) n where
  module := restrictModule F S.module
  valueIso x := S.valueIso (op (F.obj x.unop))
  action_eq x y p r a := by
    have h := S.action_eq _ _ p r ((EnrichedFunctor.op (V := Cochains k) F).dgMap p a)
    rw [shiftActionDegree, ← EnrichedFunctor.comp_dgMap, ← EnrichedFunctor.comp_dgMap] at h
    exact h

variable (SM : ModuleShiftModel M n) (SN : ModuleShiftModel N n)
  (hP : P = (restrictShift F SN).module) (hQ : Q = restrictModule F N) (u : dgCycles k M Q)

/-- The shift of a closed degree-zero map `u` from `M` to the restriction `Q` of `N`, as a map
from the shift model of `M` to the restriction `P` of the shift model of `N`. -/
private noncomputable def shiftToRestriction : SM.module ⟶ P :=
  (dg_diagram_module_shift_map k C M _ ((DGFunctor.homEquivDGCycles k M Q).symm u ≫ eqToHom hQ) n
    SM (restrictShift F SN)).map ≫ eqToHom hP.symm

/-- At every object `x`, the component of the shift of `u` in degree `r` is the component of `u`
in degree `r + n`, up to the value isomorphisms of the two shift models. Here `z` is the image of
`x`, where `N` and its shift model take the values that `Q` and `P` take at `x`. -/
private theorem shiftToRestriction_f {x : Cᵒᵖ} {z : Dᵒᵖ} (hz : op (F.obj x.unop) = z)
    (h₁ : P.toEnrichedFunctor.obj x = SN.module.toEnrichedFunctor.obj z)
    (h₂ : Q.toEnrichedFunctor.obj x = N.toEnrichedFunctor.obj z) (r : ℤ) :
    (moduleComponent (shiftToRestriction F SM SN hP hQ u) x).f r ≫ (eqToIso h₁).hom.f r ≫
        (SN.valueIso z).hom.f r ≫
        ((N.toEnrichedFunctor.obj z).shiftFunctorObjXIso n r (r + n) rfl).hom =
      (SM.valueIso x).hom.f r ≫
        ((M.toEnrichedFunctor.obj x).shiftFunctorObjXIso n r (r + n) rfl).hom ≫
        (DGFunctor.dgApp k 0 x u.1 : Cochain _ _ 0).v (r + n) (r + n) (add_zero _) ≫
        (eqToIso h₂).hom.f (r + n) := by
  subst hP hQ hz
  have h := congrArg (HomologicalComplex.Hom.f · r) ((dg_diagram_module_shift_map k C M _
    ((DGFunctor.homEquivDGCycles k M _).symm u) n SM (restrictShift F SN)).normalized x)
  have hu : (moduleComponent ((DGFunctor.homEquivDGCycles k M _).symm u) x).f (r + n) =
      (DGFunctor.dgApp k 0 x u.1 : Cochain _ _ 0).v (r + n) (r + n) (add_zero _) := by
    simp only [moduleComponent, Cocycle.homOf, Cocycle.mk, DGNatTrans.dgApp_eq_dgClosedHom,
      ← DGFunctor.dgApp_homEquivDGCycles_apply, Equiv.apply_symm_apply]
  simp only [HomologicalComplex.comp_f, CochainComplex.shiftFunctor_map_f', hu] at h
  rw [shiftToRestriction, eqToHom_refl, eqToHom_refl, Category.comp_id, Category.comp_id]
  -- The remaining transports are identities by definition.
  exact h

end

/-- Shifting the source adjunction unit fixes the entire induction comparison. -/
@[nolint defsWithUnderscore]
public noncomputable def dg_diagram_shifted_induction_unit (k : Type u) [Field k] (A B : DGCat k)
    (f : A ⟶ B) (T : EnvelopingMap f) (R : RestrictionModel T.functor)
    (L : ExtensionModel T.functor R) (M : DGDerivedModules k (enveloping A A)) (n : ℤ)
    (SM : CofibrantShiftModel M n) (SN : CofibrantShiftModel (L.functor.obj M) n) :
    ShiftedInductionUnitModel L M n SM SN where
  map := shiftToRestriction T.functor SM.toModuleShiftModel SN.toModuleShiftModel (R.object_eq _)
    (R.object_eq _) ⟨L.unit M, (mem_dgCycles k).2 (L.unit_closed M)⟩
  normalized x y := shiftToRestriction_f T.functor SM.toModuleShiftModel SN.toModuleShiftModel
    (R.object_eq _) (R.object_eq _) _ (congrArg op (T.object_eq (op x, y.unop))) _ _

end WantedExt.AlgebraicGeometry.DGInductionDiagramFoundationsWanted
