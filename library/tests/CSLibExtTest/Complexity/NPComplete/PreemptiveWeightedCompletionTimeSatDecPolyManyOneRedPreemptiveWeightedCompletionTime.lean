/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Complexity.NPComplete.PreemptiveWeightedCompletionTimeSatDecPolyManyOneRedPreemptiveWeightedCompletionTime

/-! Test that the same reduction accepts a satisfiable formula and rejects a contradiction. -/

namespace CSLibExtTest.Complexity.NPComplete.PreemptiveWeightedCompletionTimeSatDecPolyManyOneRedPreemptiveWeightedCompletionTime

open Cslib.CookLevin
open MetaMathlibExt.Complexity.NPComplete.PreemptiveWeightedCompletionTime

private def satisfiable : CNF := [[(0, true), (1, false)], [(1, true)]]

private def contradictory : CNF := [[(0, true)], [(0, false)]]

example : ∃ f : List Bool → List Bool, Cslib.Complexity.IsPolyTime f ∧
    preemptiveWeightedCompletionTimeDec (f (encodeCNF satisfiable)) = true ∧
    preemptiveWeightedCompletionTimeDec (f (encodeCNF contradictory)) = false ∧
    preemptiveWeightedCompletionTimeDec (f []) = false := by
  classical
  obtain ⟨f, hf, he⟩ := satDec_polyManyOneRed_preemptiveWeightedCompletionTime
  refine ⟨f, hf, ?_, ?_, ?_⟩
  · rw [← he]
    have h : IsSATEncoded (encodeCNF satisfiable) := by
      refine ⟨satisfiable, rfl, fun _ => true, fun c hc => ?_⟩
      rcases List.mem_cons.mp hc with rfl | hlast
      · exact ⟨0, true, by simp, rfl⟩
      · obtain rfl := List.mem_singleton.mp hlast
        exact ⟨1, true, by simp, rfl⟩
    simp [satDec, SATLang, h]
  · rw [← he]
    have h : ¬ IsSATEncoded (encodeCNF contradictory) := by
      rintro ⟨φ, heq, v, hv⟩
      have hφ : φ = contradictory := encodeCNF_injective heq
      subst φ
      have check (b : Bool) : v 0 = b := by
        obtain ⟨n, p, hm, heval⟩ := hv [(0, b)] (by cases b <;> simp [contradictory])
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj (List.mem_singleton.mp hm)
        exact heval
      cases (check false).symm.trans (check true)
    simp [satDec, SATLang, h]
  · rw [← he]
    have h (φ : CNF) : encodeCNF φ ≠ [] := by
      intro hn
      have := congrArg List.length hn
      rw [encodeCNF_length] at this
      simp only [List.length_nil] at this
      omega
    simp [satDec, SATLang, IsSATEncoded, h]

end CSLibExtTest.Complexity.NPComplete.PreemptiveWeightedCompletionTimeSatDecPolyManyOneRedPreemptiveWeightedCompletionTime
