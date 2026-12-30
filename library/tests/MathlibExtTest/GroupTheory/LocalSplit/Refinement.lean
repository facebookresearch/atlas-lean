/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.GroupTheory.LocalSplit.Refinement

open LocalSplit
open MathlibExt.GroupTheory.LocalizedGroupRingProjectiveKrullSchmidtKourovka4Problem55Wanted

variable {S M : Type} [Ring S] [AddCommGroup M] [Module S M]

example {ι : Type} [DecidableEq ι] {N : ι → Submodule S M} (h : IsProjectiveDecomposition N)
    [Module.Finite S M] (i : ι) : Module.Finite S (N i) := (component_retract h.1 i).finite

example [Module.Finite S M] [Module.Projective S M]
    (all : ∀ (T : Type) [AddCommGroup T] [Module S T], Module.Projective S T →
      Module.Finite S T → HasUniqueProjectiveDecomposition S T)
    (h : IsIndecomposable S M) : Retracts S M M := by
  have hi : Retracts S M (M × M) := ⟨LinearMap.inl _ _ _, LinearMap.fst _ _ _, fun _ => rfl⟩
  exact or_self_iff.mp (retract_or all h hi)
