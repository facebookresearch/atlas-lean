/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Complexity.NPComplete.SteinerTreeUndirectedPathGraphsHardness
import CSLibExt.Computability.Complexity.DenseToBinary

/-! # The reduction from SAT to Steiner tree on undirected path graphs preserves decisions -/

namespace CSLibExtTest.Complexity.NPComplete.SteinerTreeUndirectedPathGraphsHardness

open Cslib.CookLevin (encodeCNF satDec)
open Cslib.Complexity.DenseSAT.ToBinary (satDec_encodeCNF satDec_of_decodeCNF_eq_none)
open MetaMathlibExt.Complexity.NPComplete.SteinerTreeUndirectedPathGraphs

/-- One reduction accepts the encoding of the satisfiable formula `(x₀ ∨ x₁) ∧ ¬x₀`, and rejects
the encoding of the unsatisfiable formula `x₀ ∧ ¬x₀` and a bit string that encodes no formula. -/
example : ∃ f : List Bool → List Bool, MetaMathlibExt.ComplexityTheory.IsPolyTime f ∧
    steinerTreeUndirectedPathGraphsDec (f (encodeCNF [[(0, true), (1, true)], [(0, false)]])) =
      true ∧
    steinerTreeUndirectedPathGraphsDec (f (encodeCNF [[(0, true)], [(0, false)]])) = false ∧
    steinerTreeUndirectedPathGraphsDec (f [true]) = false := by
  obtain ⟨f, poly, same⟩ := satDec_polyManyOneRed_steinerTreeUndirectedPathGraphs
  have yes : satDec (encodeCNF [[(0, true), (1, true)], [(0, false)]]) = true := by
    rw [satDec_encodeCNF]
    refine ⟨fun x => x == 1, fun c hc => ?_⟩
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
    rcases hc with rfl | rfl
    exacts [⟨1, true, by simp, rfl⟩, ⟨0, false, by simp, rfl⟩]
  have no : satDec (encodeCNF [[(0, true)], [(0, false)]]) = false := by
    rw [Bool.eq_false_iff, ne_eq, satDec_encodeCNF]
    rintro ⟨v, hv⟩
    have h₁ := hv [(0, true)] (by simp)
    have h₂ := hv [(0, false)] (by simp)
    simp at h₁ h₂
    grind
  have bad : satDec [true] = false := satDec_of_decodeCNF_eq_none (by decide)
  exact ⟨f, poly, same _ ▸ yes, same _ ▸ no, same _ ▸ bad⟩

end CSLibExtTest.Complexity.NPComplete.SteinerTreeUndirectedPathGraphsHardness
