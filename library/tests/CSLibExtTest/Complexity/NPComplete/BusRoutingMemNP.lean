/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Complexity.NPComplete.BusRoutingMemNP

/-!
# Tests for BUS ROUTING in NP

The same verifier works for arbitrarily many isolated vertices. With just one arc, the path
has no interior vertices. Duplicating its key with a different weight must cause rejection.
-/

namespace CSLibExtTest.Complexity.NPComplete.BusRoutingMemNP

open MetaMathlibExt.BitstringEncoding
open MetaMathlibExt.Complexity.NPComplete BusRouting

example : ∃ (p : Polynomial ℕ) (V : List Bool × List Bool → Bool),
    MetaMathlibExt.ComplexityTheory.IsPolyTime V ∧
    ∀ (n : ℕ), 1 < n →
      let yes := bitEncode ((n, [(0, 1)], 0, 1, [((0, 1), 7)], 7) : BusRoutingInstance)
      let dup := bitEncode ((n, [(0, 1)], 0, 1, [((0, 1), 7), ((0, 1), 2)], 7) : BusRoutingInstance)
      (∃ w, w.length ≤ p.eval yes.length ∧ V (yes, w) = true) ∧
      ¬ ∃ w, w.length ≤ p.eval dup.length ∧ V (dup, w) = true := by
  classical
  obtain ⟨p, V, hv, spec⟩ := busRouting_mem_NP
  refine ⟨p, V, hv, fun n hn => ?_⟩
  dsimp only
  rw [← spec, ← spec]
  simp only [busRoutingDec, bitDecode_bitEncode, decide_eq_true_eq]
  have reach : ∀ {a b : ℕ}, Relation.TransGen (fun x y => (x, y) ∈ [(0, 1)]) a b →
      a = 0 ∧ b = 1 := by
    intro a b h
    induction h with
    | single h => simpa using h
    | tail _ h ih => simp at h; omega
  constructor
  · refine ⟨⟨⟨?_, fun v h => by have := reach h; omega, ?_⟩, by simp, ?_, by simp⟩,
      [0, 1], ⟨rfl, rfl, by decide, by simp⟩, ?_⟩
    · simp [PathWithForbiddenPairs.WellFormed, toMustPairs, hn, Nat.zero_lt_of_lt hn]
    · simp only [toMustPairs, List.map_cons, List.map_nil, List.mem_singleton]
      rintro _ rfl
      exact .single rfl
    · intro u v h
      obtain ⟨rfl, rfl⟩ := reach h
      exact List.mem_cons_self
    · have h : InPathClosure [0, 1] 0 1 := .single (by decide)
      simp [closureWeight, h]
  · exact fun h => (by decide : ¬ ([(0, 1), (0, 1)] : List (ℕ × ℕ)).Nodup) h.1.2.1

end CSLibExtTest.Complexity.NPComplete.BusRoutingMemNP
