/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.Homology.ShortComplex.Abelian
public import Mathlib.Algebra.Homology.ShortComplex.Exact

/-! Exactness implies epimorphy for a factor through a monomorphism. -/

@[expose] public section

open CategoryTheory Limits

namespace CategoryTheory.ShortComplex

universe u v

variable {C : Type u} [Category.{v} C] [Abelian C]

/-- If the first differential of an exact short complex factors through a
monomorphism into its middle object, that factor is an epimorphism. -/
lemma Exact.epi_factor_through_mono {S : ShortComplex C} (hS : S.Exact)
    {B : C} (i : B ⟶ S.X₂) [Mono i] (hi : i ≫ S.g = 0)
    (f : S.X₁ ⟶ B) (hf : f ≫ i = S.f) : Epi f := by
  let j : B ⟶ kernel S.g := kernel.lift S.g i hi
  have hj : j ≫ kernel.ι S.g = i := by
    dsimp only [j]
    exact kernel.lift_ι _ _ _
  haveI : Mono j := mono_of_mono_fac hj
  have hfj : f ≫ j = kernel.lift S.g S.f S.zero := by
    apply (cancel_mono (kernel.ι S.g)).1
    simp only [Category.assoc, hj, kernel.lift_ι, hf]
  haveI : Epi (kernel.lift S.g S.f S.zero) := hS.epi_kernelLift
  haveI : Epi (f ≫ j) := by
    rw [hfj]
    infer_instance
  haveI : Epi j := epi_of_epi f j
  haveI : IsIso j := isIso_of_mono_of_epi j
  simpa only [Category.assoc, IsIso.hom_inv_id, Category.comp_id] using
    (inferInstance : Epi ((f ≫ j) ≫ inv j))

/-- A subsequent morphism annihilating such a factor is zero. -/
lemma Exact.factor_comp_eq_zero {S : ShortComplex C} (hS : S.Exact)
    {B D : C} (i : B ⟶ S.X₂) [Mono i] (hi : i ≫ S.g = 0)
    (f : S.X₁ ⟶ B) (hf : f ≫ i = S.f)
    (t : B ⟶ D) (ht : f ≫ t = 0) : t = 0 := by
  haveI : Epi f := hS.epi_factor_through_mono i hi f hf
  apply (cancel_epi f).1
  simpa using ht

end CategoryTheory.ShortComplex
