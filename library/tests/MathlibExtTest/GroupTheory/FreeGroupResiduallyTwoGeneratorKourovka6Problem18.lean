/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GroupTheory.FreeGroupResiduallyTwoGeneratorKourovka6Problem18

/-! # Regression test for the quotient convention in the residual property -/

open MathlibExt.GroupTheory.FreeGroupResiduallyTwoGeneratorKourovka6Problem18Wanted

/-- The maps testing laws need not be onto, but the maps out of the rank-two group must be. -/
example : ¬ (∀ (ι : Type) (K : ι → Type) [∀ i, Group (K i)],
    (∀ i, ∃ a b : K i, Subgroup.closure {a, b} = ⊤) →
    (∀ w : FreeGroup ℕ, w ≠ 1 → ∃ i, ∃ φ : FreeGroup ℕ →* K i, φ w ≠ 1) →
    ∀ w : FreeGroup (Fin 2), w ≠ 1 →
      ∃ i, ∃ φ : FreeGroup (Fin 2) →* K i, Function.Surjective φ ∧ φ w ≠ 1) :=
  freeGroupResiduallyInTwoGeneratorClass_refuted
