/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.CategoryTheory.DGSplitInductionMate

/-!
# Tests for the induction unit mate
-/

open CategoryTheory
open MathlibExt.DGSource MathlibExt.CategoryTheory.DGModelContracts
open MathlibExt.CategoryTheory.DGQuasiFunctorModels
open MathlibExt.CategoryTheory.DGScalarExtensionModels
open MathlibExt.CategoryTheory.DGModuleConeShiftModels
open MathlibExt.CategoryTheory.DGSplitInductionMate

universe u
variable {k : Type u} [Field k] {A B : DGCat k} {f : A ⟶ B} {R : RestrictionModel f}
  (L : ExtensionModel f R) (M : DGDerivedModules k A)

-- Transposing the unit at a supplied shift back gives the literal identity cycle.
example (n : ℤ) (S : CofibrantShiftModel M n) :
    let N : DGDerivedModules k A := ⟨S.module, S.cofibrant⟩
    (L.homIso N (L.functor.obj N).obj).inv.f 0 (L.unit N) =
      moduleCycle (𝟙 (L.functor.obj N).obj) := by
  intro N
  rw [← identity_mate L N, ← ModuleCat.comp_apply, ← HomologicalComplex.comp_f,
    Iso.hom_inv_id, HomologicalComplex.id_f]
  rfl

-- With this target the two composites in the homotopy equivalence are identities.
noncomputable example : ModuleHomotopyEquivalence (𝟙 (L.functor.obj M).obj) where
  inverse := 𝟙 _
  left := 0
  right := 0
  left_eq := by simp [moduleCycle, DGFunctor.homEquivDGCycles_id]
  right_eq := by simp [moduleCycle, DGFunctor.homEquivDGCycles_id]
