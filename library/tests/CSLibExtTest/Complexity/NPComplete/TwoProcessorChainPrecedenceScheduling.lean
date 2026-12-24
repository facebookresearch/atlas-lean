/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Complexity.NPComplete.TwoProcessorChainPrecedenceScheduling

/-!
# Tests for the reduction to two-processor chain scheduling
-/

open Cslib.CookLevin
open MetaMathlibExt.Complexity.NPComplete.TwoProcessorChainPrecedenceScheduling

-- The same polynomial map works for satisfiable, inconsistent and malformed inputs.
example : ∃ f : List Bool → List Bool, MetaMathlibExt.ComplexityTheory.IsPolyTime f ∧
    twoProcessorChainPrecedenceSchedulingDec (f (encodeCNF [[(3, true)]])) = true ∧
    twoProcessorChainPrecedenceSchedulingDec
      (f (encodeCNF [[(3, true)], [(3, false)]])) = false ∧
    twoProcessorChainPrecedenceSchedulingDec (f []) = false := by
  obtain ⟨f, hf, h⟩ := satDec_polyManyOneRed_twoProcessorChainPrecedenceScheduling
  refine ⟨f, hf, ?_⟩
  have valid (φ : CNF) : IsSATEncoded (encodeCNF φ) ↔ CNFSat φ := by
    simp [IsSATEncoded, encodeCNF_injective.eq_iff]
  rw [← h, ← h, ← h, satDec, satDec, satDec]
  have yes : CNFSat [[(3, true)]] := ⟨fun _ => true, by simp⟩
  have no : ¬ CNFSat [[(3, true)], [(3, false)]] := by
    simp [CNFSat]
  have malformed : ¬ IsSATEncoded [] := by
    simp [IsSATEncoded, encodeCNF]
  exact ⟨ite_eq_left ((valid _).mpr yes), ite_eq_right (fun hx => no ((valid _).mp hx)),
    ite_eq_right malformed⟩
