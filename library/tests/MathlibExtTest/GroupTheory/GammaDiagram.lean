/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GroupTheory.GammaDiagram

open MathlibExt.GroupTheory.GammaDiagramNilpotentCompletionKourovka6Problem36Wanted

example : existsGammaDiagramNotNilpotentCompletion :=
  existsGammaDiagramNotNilpotentCompletion_holds

-- Check the indexing at the first two transitions.
example : ∃ (D : ℕ → Type) (_ : ∀ i, Group (D i)) (f : ∀ i, D (i + 1) →* D i),
    Subsingleton (D 0) ∧ (f 1).ker = commutator (D 2) := by
  obtain ⟨D, inst, f, surj, ker, _⟩ := existsGammaDiagramNotNilpotentCompletion_holds
  refine ⟨D, inst, f, ?_, ker 1⟩
  have trivial (x : D 0) : x = 1 := by
    obtain ⟨y, rfl⟩ := surj 0 x
    rw [← MonoidHom.mem_ker, ker]
    exact Subgroup.mem_top _
  exact ⟨fun x y => (trivial x).trans (trivial y).symm⟩
