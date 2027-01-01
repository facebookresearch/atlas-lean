/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.CategoryTheory.DGInductionOfShift
import MathlibExt.CategoryTheory.DGScalarExtensionModels

/-!
# Test strict invertibility of the induced comparison
-/

open CategoryTheory CochainComplex.HomComplex
open MathlibExt.DGSource MathlibExt.CategoryTheory.DGModelContracts
open MathlibExt.CategoryTheory.DGQuasiFunctorModels
open MathlibExt.CategoryTheory.DGScalarExtensionModels
open MathlibExt.CategoryTheory.DGModuleConeShiftModels
open MathlibExt.CategoryTheory.DGInductionOfShift

universe u

-- The image is invertible on the specified underlying modules in every degree.
example {k : Type u} [Field k] {A B : DGCat k} {f : A ⟶ B} {R : RestrictionModel f}
    (L : ExtensionModel f R) {M : DGDerivedModules k A} {n : ℤ}
    (S : CofibrantShiftModel M n) :
    ∃ a : DGHom k n (⟨S.module, S.cofibrant⟩ : DGDerivedModules k A) M,
      ∀ (x : Bᵒᵖ) (r : ℤ),
        IsIso ((DGFunctor.dgApp k n x (L.functor.dgMap n a) : Cochain _ _ n).v r (r + n) rfl) := by
  obtain ⟨a, _, e, he, _⟩ := exists_induced L.functor S
  refine ⟨a, fun x r => ?_⟩
  rw [← he x r]
  infer_instance
