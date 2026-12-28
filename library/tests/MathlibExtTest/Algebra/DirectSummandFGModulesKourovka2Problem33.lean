/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Algebra.DirectSummandFGModulesKourovka2Problem33

/-!
# Internal decompositions into finitely generated submodules

Over a left Noetherian ring, a complemented submodule of a direct sum of finitely generated
left modules need not be an internal direct sum of finitely generated submodules.
-/

open MathlibExt.Algebra.DirectSummandFGModulesKourovka2Problem33Wanted

example : ¬ ∀ (R : Type) [Ring R] [IsNoetherianRing R] (ι : Type) (M : ι → Type)
    [∀ i, AddCommGroup (M i)] [∀ i, Module R (M i)], (∀ i, Module.Finite R (M i)) →
    ∀ N : Submodule R (DirectSum ι M), (∃ N', IsCompl N N') →
      ∃ (κ : Type) (_ : DecidableEq κ) (A : κ → Submodule R N),
        (∀ i, Module.Finite R (A i)) ∧ DirectSum.IsInternal A := by
  intro h
  apply directSummandOfSumOfFGModulesIsSumOfFG_refuted
  intro R hR hNoeth ι M hAdd hMod hfin N hN
  obtain ⟨κ, hκ, A, hA, hsum⟩ := h R ι M hfin N hN
  exact ⟨κ, fun i ↦ ↥(A i), inferInstance, inferInstance, hA,
    ⟨(LinearEquiv.ofBijective (DirectSum.coeLinearMap A) hsum).symm⟩⟩
