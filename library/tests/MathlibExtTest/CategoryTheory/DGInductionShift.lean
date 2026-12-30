/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.CategoryTheory.DGInductionShift

/-! The comparison has the prescribed restricted composite and is unique with this property. -/

open CategoryTheory
open MathlibExt.DGSource
open MathlibExt.CategoryTheory.DGModelContracts
open MathlibExt.CategoryTheory.DGQuasiFunctorModels
open MathlibExt.CategoryTheory.DGScalarExtensionModels
open MathlibExt.CategoryTheory.DGBimoduleEnvelopingModels
open MathlibExt.CategoryTheory.DGModuleConeShiftModels
open MathlibExt.CategoryTheory.DGBimodulePushforwardModels
open MathlibExt.CategoryTheory.DGInductionCoherenceModels
open WantedExt.AlgebraicGeometry.DGInductionDiagramFoundationsWanted

universe u

variable (k : Type u) [Field k] (A B : DGCat k) (f : A ⟶ B) (T : EnvelopingMap f)
  (R : RestrictionModel T.functor) (L : ExtensionModel T.functor R)
  (M : DGDerivedModules k (enveloping A A)) (n : ℤ) (SM : CofibrantShiftModel M n)
  (SN : CofibrantShiftModel (L.functor.obj M) n) (U : ShiftedInductionUnitModel L M n SM SN)

example (m : (L.functor.obj ⟨SM.module, SM.cofibrant⟩).obj ⟶ SN.module) :
    m = (dg_diagram_induction_shift k A B f T R L M n SM SN U).map ↔
      dgComp k (L.unit ⟨SM.module, SM.cofibrant⟩) (R.functor.dgMap 0 (moduleCycle m)) rfl =
        moduleCycle U.map := by
  let I := dg_diagram_induction_shift k A B f T R L M n SM SN U
  rw [← L.hom_formula, ← I.mate_eq]
  constructor
  · rintro rfl
    rfl
  · intro h
    apply (DGFunctor.homEquivDGCycles k _ _).injective
    apply Subtype.ext
    exact (ConcreteCategory.bijective_of_isIso
      ((L.homIso ⟨SM.module, SM.cofibrant⟩ SN.module).hom.f 0)).1 h
