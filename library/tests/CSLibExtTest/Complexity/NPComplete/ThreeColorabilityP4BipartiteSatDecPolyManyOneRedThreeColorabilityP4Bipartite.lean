/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import CSLibExt.Complexity.NPComplete.ThreeColorabilityP4BipartiteSatDecPolyManyOneRedThreeColorabilityP4Bipartite

namespace MetaMathlibExt.Complexity.NPComplete.ThreeColorabilityP4Bipartite

open Cslib.CookLevin Cslib.Logic.LegacyPL Cslib.Complexity

-- The same reduction accepts a satisfiable pair of clauses and rejects opposite unit clauses.
example :
    ∃ f : List Bool → List Bool, IsPolyTime f ∧
      threeColorabilityP4BipartiteDec (f (encodeCNF [[(1, true), (2, false)], [(2, true)]])) =
        true ∧
      threeColorabilityP4BipartiteDec (f (encodeCNF [[(1, true)], [(1, false)]])) = false := by
  obtain ⟨f, hf, h⟩ := satDec_polyManyOneRed_threeColorabilityP4Bipartite
  refine ⟨f, hf, ?_, ?_⟩
  · rw [← h]
    unfold satDec
    apply ite_eq_left
    refine ⟨_, rfl, fun _ => true, ?_⟩
    intro C hC
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hC
    rcases hC with rfl | rfl
    · exact ⟨1, true, by simp, rfl⟩
    · exact ⟨2, true, by simp, rfl⟩
  · rw [← h]
    unfold satDec
    apply ite_eq_right
    rintro ⟨φ, he, v, hv⟩
    have := encodeCNF_injective he
    subst φ
    have ht := hv [(1, true)] (by simp)
    have hf' := hv [(1, false)] (by simp)
    simp at ht hf'
    grind

end MetaMathlibExt.Complexity.NPComplete.ThreeColorabilityP4Bipartite
