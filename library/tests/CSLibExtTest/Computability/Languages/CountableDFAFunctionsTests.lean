/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import CSLibExt.Computability.Languages.CountableDFAFunctions

open scoped Computability

-- The constant-one function is Barak's default for strings that do not encode a DFA.
private theorem one_mem : (fun _ : List Bool => true) ∈ DFA.computableFunctions Bool := by
  let M : DFA Bool Unit := ⟨fun _ _ => (), (), Set.univ⟩
  exact ⟨Unit, inferInstance, M, Set.ext fun _ => iff_of_true trivial rfl⟩

-- In the book's surjection formulation, the enumeration is onto the functions, not the machines.
example : ∃ e : ℕ → DFA.computableFunctions Bool, Function.Surjective e :=
  (DFA.countable_computableFunctions Bool).exists_surjective ⟨_, one_mem⟩

-- One binary function disagrees with each finite DFA on at least one word.
example : ∃ f : List Bool → Bool, ∀ (σ : Type) [Fintype σ] (M : DFA Bool σ),
    ∃ w, ¬ (w ∈ M.accepts ↔ f w = true) := by
  obtain ⟨f, hf⟩ := DFA.exists_notMem_computableFunctions Bool
  refine ⟨f, fun σ _ M => ?_⟩
  by_contra! h
  exact hf ⟨σ, inferInstance, M, Set.ext h⟩
