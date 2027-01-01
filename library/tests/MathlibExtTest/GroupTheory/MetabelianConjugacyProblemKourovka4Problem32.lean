/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GroupTheory.MetabelianConjugacyProblemKourovka4Problem32

/-! The conjugacy problem of the free metabelian group of rank two is decidable. -/

open MathlibExt.GroupTheory.MetabelianConjugacyProblemKourovka4Problem32Wanted

example : ComputablePred fun w : List (Fin 2 × Bool) × List (Fin 2 × Bool) =>
    ∃ g : FreeGroup (Fin 2),
      g * FreeGroup.mk w.1 * g⁻¹ * (FreeGroup.mk w.2)⁻¹ ∈ metabelianPresentationKernel 2 ∅ :=
  metabelianConjugacyProblemDecidable_holds 2 ∅

example (n : ℕ) (R : Finset (FreeGroup (Fin n))) :
    Subgroup.derivedSeries (FreeGroup (Fin n)) 2 ≤ metabelianPresentationKernel n R :=
  fun _ hx => Subgroup.subset_normalClosure (Or.inr hx)
