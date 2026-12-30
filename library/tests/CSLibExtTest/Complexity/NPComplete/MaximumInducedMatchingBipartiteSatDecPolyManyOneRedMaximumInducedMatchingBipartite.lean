/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Complexity.NPComplete.MaximumInducedMatchingBipartiteSatDecPolyManyOneRedMaximumInducedMatchingBipartite
import CSLibExt.Computability.Complexity.DenseToBinary

/-! # Decision preservation on concrete SAT inputs -/

namespace CSLibExtTest.Complexity.NPComplete
namespace MaximumInducedMatchingBipartiteSatDecPolyManyOneRedMaximumInducedMatchingBipartite

open MetaMathlibExt.Complexity.NPComplete.MaximumInducedMatchingBipartite
open Cslib.CookLevin Cslib.Complexity.DenseSAT.ToBinary

-- The first two clauses force both variables to be false.
private def constrained (last : Bool) : CNF :=
  [[(0, false)], [(0, true), (1, false)], [(1, last)]]

private theorem accepts_and_rejects :
    ∃ f : List Bool → List Bool, MetaMathlibExt.ComplexityTheory.IsPolyTime f ∧
      maximumInducedMatchingBipartiteDec (f (encodeCNF (constrained false))) = true ∧
      maximumInducedMatchingBipartiteDec (f (encodeCNF (constrained true))) = false ∧
      maximumInducedMatchingBipartiteDec (f [true]) = false := by
  obtain ⟨f, hf, hh⟩ := satDec_polyManyOneRed_maximumInducedMatchingBipartite
  refine ⟨f, hf, ?_, ?_, ?_⟩
  · rw [← hh, satDec_encodeCNF]
    refine ⟨fun _ => false, ?_⟩
    intro C hC
    simp only [constrained, List.mem_cons, List.not_mem_nil, or_false] at hC
    rcases hC with rfl | rfl | rfl
    · exact ⟨0, false, by simp, rfl⟩
    · exact ⟨1, false, by simp, rfl⟩
    · exact ⟨1, false, by simp, rfl⟩
  · rw [← hh, Bool.eq_false_iff, ne_eq, satDec_encodeCNF]
    rintro ⟨v, hv⟩
    have unit (i : ℕ) (b : Bool) (hb : [(i, b)] ∈ constrained true) : v i = b := by
      obtain ⟨x, c, hc, hval⟩ := hv _ hb
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (List.mem_singleton.mp hc)
      exact hval
    have h₀ := unit 0 false (by simp [constrained])
    have h₁ := unit 1 true (by simp [constrained])
    obtain ⟨x, b, hm, hval⟩ := hv [(0, true), (1, false)] (by simp [constrained])
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hm
    rcases hm with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact Bool.noConfusion (h₀.symm.trans hval)
    · exact Bool.noConfusion (h₁.symm.trans hval)
  · rw [← hh]
    exact satDec_of_decodeCNF_eq_none rfl

end MaximumInducedMatchingBipartiteSatDecPolyManyOneRedMaximumInducedMatchingBipartite
end CSLibExtTest.Complexity.NPComplete
