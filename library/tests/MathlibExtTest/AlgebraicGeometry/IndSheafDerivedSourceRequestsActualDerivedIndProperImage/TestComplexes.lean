/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.AlgebraicGeometry.IndSheafDerivedSourceRequestsActualDerivedIndProperImage.TestComplexes

open CategoryTheory CategoryTheory.Limits HomologicalComplex
open MathlibExt.AlgebraicGeometry.IndSheafResolutions

example {C : Type*} [Category.{0} C] [Abelian C] [Abelian (Ind C)]
    {I : CochainComplex (Ind C) ℤ} (hI : I.Acyclic)
    (ha : Adapted (Ind.yoneda (C := C)).essImage I) (B : C)
    (t : Ind.yoneda.obj B ⟶ I.X 0) (ht : t ≫ I.d 0 1 = 0) :
    ∃ s : Ind.yoneda.obj B ⟶ I.X (-1), s ≫ I.d (-1) 0 = t := by
  let u := I.liftCycles t 1 ((ComplexShape.up ℤ).next_eq' rfl) ht
  obtain ⟨s, hs⟩ := lift_cycle hI ha B u
  refine ⟨s, ?_⟩
  change s ≫ I.d (0 - 1) 0 = t
  rw [← I.toCycles_i (0 - 1) 0, ← Category.assoc, hs]
  exact I.liftCycles_i _ _ _ _
