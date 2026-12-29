/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Complexity.NPComplete.IteratedWeakDominanceHardness

/-! # Tests for the reduction to iterated weak dominance -/

namespace MetaMathlibExt.Complexity.NPComplete.IteratedWeakDominance

open Cslib.CookLevin

example : ∃ f : List Bool → List Bool, ComplexityTheory.IsPolyTime f ∧
    -- No bits is a malformed SAT instance, not the empty formula.
    iteratedWeakDominanceDec (f []) = false ∧
    -- No clauses.
    iteratedWeakDominanceDec (f (encodeCNF [])) = true ∧
    -- One positive unit clause.
    iteratedWeakDominanceDec (f (encodeCNF [[(0, true)]])) = true ∧
    -- Opposite unit clauses.
    iteratedWeakDominanceDec (f (encodeCNF [[(0, true)], [(0, false)]])) = false := by
  obtain ⟨f, hf, he⟩ := satDec_polyManyOneRed_iteratedWeakDominance
  refine ⟨f, hf, ?_, ?_, ?_, ?_⟩ <;> rw [← he]
  · have hn : [] ∉ SATLang := by
      rintro ⟨φ, hφ, _⟩
      have hl := encodeCNF_length φ
      rw [hφ, List.length_nil] at hl
      omega
    simp [satDec, hn]
  · have hy : encodeCNF [] ∈ SATLang := ⟨[], rfl, fun _ => false, by simp⟩
    simp [satDec, hy]
  · have hy : encodeCNF [[(0, true)]] ∈ SATLang := ⟨_, rfl, fun _ => true, by simp⟩
    simp [satDec, hy]
  · have hn : encodeCNF [[(0, true)], [(0, false)]] ∉ SATLang := by
      rintro ⟨φ, hφ, v, hv⟩
      rw [encodeCNF_injective hφ] at hv
      cases h : v 0 <;> simp [h] at hv
    simp [satDec, hn]

end MetaMathlibExt.Complexity.NPComplete.IteratedWeakDominance
