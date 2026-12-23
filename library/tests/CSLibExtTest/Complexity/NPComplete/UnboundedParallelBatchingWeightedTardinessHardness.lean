/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Complexity.NPComplete.UnboundedParallelBatchingWeightedTardinessHardness

/-!
# Reduction tests for unbounded parallel batching with weighted tardiness
-/

open Cslib.CookLevin
open MetaMathlibExt.Complexity.NPComplete.UnboundedParallelBatchingWeightedTardiness

example : ∃ f : List Bool → List Bool, Cslib.Complexity.IsPolyTime f ∧
    unboundedParallelBatchingWeightedTardinessDec (f (encodeCNF [])) = true ∧
    unboundedParallelBatchingWeightedTardinessDec (f (encodeCNF [[]])) = false ∧
    unboundedParallelBatchingWeightedTardinessDec (f []) = false := by
  classical
  obtain ⟨f, hf, h⟩ := satDec_polyManyOneRed_unboundedParallelBatchingWeightedTardiness
  have yes : IsSATEncoded (encodeCNF []) := ⟨[], rfl, fun _ => false, by simp⟩
  have no : ¬ IsSATEncoded (encodeCNF [[]]) := by
    rintro ⟨φ, he, v, hv⟩
    have := encodeCNF_injective he
    subst φ
    simpa using hv [] (by simp)
  have malformed : ¬ IsSATEncoded [] := by
    rintro ⟨φ, he, _⟩
    have hd := decodeCNF_encodeCNF φ
    rw [he] at hd
    cases hd
  exact ⟨f, hf, by simp [← h, satDec, SATLang, yes, no, malformed]⟩
