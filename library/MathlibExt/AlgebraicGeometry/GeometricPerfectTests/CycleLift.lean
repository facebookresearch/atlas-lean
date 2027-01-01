/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.AlgebraicGeometry.GeometricPerfectTests.ShiftCycles
public import MathlibExt.AlgebraicGeometry.GeometricPerfectTests.ShiftFibration
public import MathlibExt.AlgebraicGeometry.GeometricPerfectTests.HomPostcompose

/-!
# Lifting closed homogeneous module maps

A closed homogeneous map from a projectively cofibrant right DG module lifts through any
module trivial fibration, in the same degree and with the prescribed image.
-/

public section

open CategoryTheory MathlibExt.DGSource
open MathlibExt.CategoryTheory.DGModelContracts MathlibExt.CategoryTheory.DGQuasiFunctorModels
open MathlibExt.CategoryTheory.DGModuleConeShiftModels CochainComplex.HomComplex

namespace MathlibExt.CategoryTheory.DGModuleShifts

universe u
variable {k : Type u} [CommRing k] {C : DGCat k} {P A B : RightModule k C}

/-- Postcomposition with a trivial fibration lifts cocycles in every degree when the source
right DG module is projectively cofibrant. -/
theorem exists_closed_homPostcompose_lift (hP : IsCofibrantModule P) (q : A ⟶ B)
    (hq : IsModuleTrivialFibration q) {n : ℤ} (b : DGHom k n P B) (hb : dgDifferential k n b = 0) :
    ∃ a : DGHom k n P A, dgDifferential k n a = 0 ∧ (homPostcompose P q).f n a = b := by
  let z : {v : DGHom k n P B // dgDifferential k n v = 0} := ⟨b, hb⟩
  obtain ⟨g, hg⟩ := hP _ _ (shiftMap n q) (shiftMap_trivial n q hq) (shiftCycleEquiv P B n z)
  let a := (shiftCycleEquiv P A n).symm g
  refine ⟨a.1, a.2, DGFunctor.dgHom_ext k fun x ↦ ?_⟩
  rw [homPostcompose_app]
  apply Cochain.ext
  intro i j hij
  subst j
  have h := congrArg (fun h ↦ (moduleComponent h x).f i) hg
  rw [moduleComponent_comp, HomologicalComplex.comp_f, shiftMap_component, shiftCycleEquiv_f] at h
  have ha := shiftCycleEquiv_f P A n a x i
  rw [show shiftCycleEquiv P A n a = g from Equiv.apply_symm_apply _ _] at ha
  rw [Cochain.comp_zero_cochain_v, Cochain.ofHom_v, ← ha]
  exact h

end MathlibExt.CategoryTheory.DGModuleShifts
