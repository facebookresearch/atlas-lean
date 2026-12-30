/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GroupTheory.SimpleTwoGeneratorEmbeddingKourovka4Problem59

open MathlibExt.GroupTheory.SimpleTwoGeneratorEmbeddingKourovka4Problem59Wanted

example (C : Type) [Group C] [Countable C] :
    ∃ (S : Type) (_ : Group S), IsSimpleGroup S ∧
      (∃ s : Fin 2 → S, Subgroup.closure (Set.range s) = ⊤) ∧ ∃ f : C →* S, Function.Injective f :=
  leastSimpleEmbeddingGeneratorCountIsTwo_holds.1.2 C

example : ¬ EmbedsInSimpleNGenerated 1 := by
  intro h
  exact Nat.not_succ_le_self 1 (leastSimpleEmbeddingGeneratorCountIsTwo_holds.2
    (show 1 ∈ {n : ℕ | 0 < n ∧ EmbedsInSimpleNGenerated n} from ⟨by decide, h⟩))
