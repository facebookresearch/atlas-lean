/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.CategoryTheory.DGShiftedInductionUnit

/-!
# Tests for the shifted unit of induction along a DG functor

The constructed map satisfies its defining formula, and it is the only map that does.
-/

namespace MathlibExtTest.CategoryTheory.DGShiftedInductionUnit

open _root_.CategoryTheory _root_.Opposite
open CochainComplex.HomComplex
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
  (SN : CofibrantShiftModel (L.functor.obj M) n)

example (x : A) (y : Aᵒᵖ) (r : ℤ) :
    (moduleComponent (dg_diagram_shifted_induction_unit k A B f T R L M n SM SN).map
        (moduleIndex A A x y)).f r ≫
      (restrictionValueIso T R SN.module x y).hom.f r ≫
      (SN.valueIso (moduleIndex B B (f.obj x) (op (f.obj y.unop)))).hom.f r ≫
      (((L.functor.obj M).obj.toEnrichedFunctor.obj
        (moduleIndex B B (f.obj x) (op (f.obj y.unop)))).shiftFunctorObjXIso n r (r + n) rfl).hom =
      (SM.valueIso (moduleIndex A A x y)).hom.f r ≫
        ((M.obj.toEnrichedFunctor.obj (moduleIndex A A x y)).shiftFunctorObjXIso n r (r + n)
          rfl).hom ≫
        (DGFunctor.dgApp k 0 (moduleIndex A A x y) (L.unit M) : Cochain _ _ 0).v
          (r + n) (r + n) (add_zero _) ≫
        (restrictionValueIso T R (L.functor.obj M).obj x y).hom.f (r + n) :=
  (dg_diagram_shifted_induction_unit k A B f T R L M n SM SN).normalized x y r

example (U : ShiftedInductionUnitModel L M n SM SN) :
    U.map = (dg_diagram_shifted_induction_unit k A B f T R L M n SM SN).map := by
  apply DGNatTrans.ext_dgApp
  intro z
  apply Cochain.ext₀
  intro r
  have h := (U.normalized z.unop.1.unop (op z.unop.2) r).trans
    ((dg_diagram_shifted_induction_unit k A B f T R L M n SM SN).normalized
      z.unop.1.unop (op z.unop.2) r).symm
  simp only [← Category.assoc, cancel_mono] at h
  exact h

end MathlibExtTest.CategoryTheory.DGShiftedInductionUnit
