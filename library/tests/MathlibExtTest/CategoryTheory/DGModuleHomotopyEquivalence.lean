/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.CategoryTheory.DGModuleHomotopyEquivalence

@[expose] public section

/-!
# Tests for homotopy equivalences between cofibrant DG modules
-/

namespace MathlibExtTest.CategoryTheory.DGModuleHomotopyEquivalence

open _root_.CategoryTheory _root_.Opposite MathlibExt.DGSource
open MathlibExt.CategoryTheory.DGModelContracts
open MathlibExt.CategoryTheory.DGQuasiFunctorModels
open MathlibExt.CategoryTheory.DGModuleHomotopyEquivalence

universe u

variable {k : Type u} [CommRing k] {C : DGCat k}

/-- The augmentation of a cofibrant replacement of a cofibrant DG module is an isomorphism in the
homotopy category. -/
example {M : RightModule k C} (hM : IsCofibrantModule M) (P : ModuleReplacement M) :
    IsIso (DGHomotopyCategory.homOf k _
      (DGFunctor.homEquivDGCycles k P.module M P.augmentation).property) :=
  isIso_homOf_homEquivDGCycles P.cofibrant hM P.augmentation fun x ↦ (P.trivialFibration x).1

/-- A pointwise quasi-isomorphism between representable DG modules is an isomorphism in the
homotopy category. -/
example {X Y : C} (f : (⟨dgRepresentable k X⟩ : RightModule k C) ⟶ ⟨dgRepresentable k Y⟩)
    (hf : ∀ x : Cᵒᵖ, QuasiIso (moduleComponent f x)) :
    IsIso (DGHomotopyCategory.homOf k _ (DGFunctor.homEquivDGCycles k _ _ f).property) :=
  isIso_homOf_homEquivDGCycles (isCofibrantModule_dgRepresentable X)
    (isCofibrantModule_dgRepresentable Y) f hf

/-- Precomposition with a pointwise quasi-isomorphism between cofibrant DG modules is an
isomorphism on the cohomology of Hom complexes in every degree. -/
example {M N : RightModule k C} (hM : IsCofibrantModule M) (hN : IsCofibrantModule N) (f : M ⟶ N)
    (hf : ∀ x : Cᵒᵖ, QuasiIso (moduleComponent f x)) (V : RightModule k C) (n : ℤ) :
    IsIso (HomologicalComplex.homologyMap (eHomWhiskerRight (Cochains k)
      (dgClosedHomOf k _ (DGFunctor.homEquivDGCycles k M N f).property)
      (ForgetEnrichment.of (Cochains k) V)) n) := by
  have := quasiIso_eHomWhiskerRight_of_isIso_homOf k _
    (isIso_homOf_homEquivDGCycles hM hN f hf) V
  infer_instance

end MathlibExtTest.CategoryTheory.DGModuleHomotopyEquivalence
