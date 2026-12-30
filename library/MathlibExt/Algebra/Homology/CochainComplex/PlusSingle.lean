/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Algebra.Homology.HomotopyCategory.Plus

/-!
# Single-complex functors in the bounded-below cochain category

The native single-complex family lifts to bounded-below cochain complexes.
The lift retains the original coefficient maps and inherits the family's
integer-shift isomorphisms through the fully faithful inclusion. In degree
zero its object is the single bounded-below input used by injective resolutions.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits

universe u v

namespace CochainComplex.Plus

variable (C : Type u) [Category.{v} C] [Preadditive C] [HasZeroObject C]

/-- The native single family lifted by its strict lower support in each degree. -/
def singleFunctors : SingleFunctors C (CochainComplex.Plus C) ℤ :=
  SingleFunctors.lift (CochainComplex.singleFunctors C) (CochainComplex.Plus.ι C)
    (fun n => (CochainComplex.plus C).lift (CochainComplex.singleFunctor C n)
      (fun _ => ⟨n, inferInstance⟩)) (fun _ => Iso.refl _)

/-- Place a coefficient object in degree `n` as a bounded-below cochain complex. -/
abbrev singleFunctor (n : ℤ) : C ⥤ CochainComplex.Plus C :=
  (singleFunctors C).functor n

instance (n : ℤ) : (singleFunctor C n).Additive := by
  dsimp only [singleFunctor, singleFunctors]
  infer_instance

/-- Forgetting the bounded-below proof gives the original native single functor. -/
def singleFunctorCompιIso (n : ℤ) :
    singleFunctor C n ⋙ CochainComplex.Plus.ι C ≅ CochainComplex.singleFunctor C n :=
  Iso.refl _

@[simp]
theorem singleFunctor_zero_obj (X : C) :
    (singleFunctor C 0).obj X =
      (⟨(CochainComplex.singleFunctor C 0).obj X, ⟨0, inferInstance⟩⟩ :
        CochainComplex.Plus C) := rfl

end CochainComplex.Plus
