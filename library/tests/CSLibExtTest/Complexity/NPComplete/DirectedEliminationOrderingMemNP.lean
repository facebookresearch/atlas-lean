/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Complexity.NPComplete.DirectedEliminationOrderingMemNP

/-!
# Directed elimination ordering: sparse inputs

A single arc needs no fill, regardless of how many isolated vertices are present. Repeating
that arc makes the input malformed. The same verifier must handle both families.
-/

namespace CSLibExtTest.Complexity.NPComplete.DirectedEliminationOrdering

open MetaMathlibExt.BitstringEncoding
open MetaMathlibExt.Complexity.NPComplete.DirectedEliminationOrdering

private def sparse (n : ℕ) : DirectedEliminationOrderingInstance := (n + 2, [(0, 1)], 0)

private def repeated (n : ℕ) : DirectedEliminationOrderingInstance := (n + 2, [(0, 1), (0, 1)], 0)

private theorem sparse_yes (n : ℕ) : directedEliminationOrderingDec (bitEncode (sparse n)) = true := by
  simp only [directedEliminationOrderingDec, bitDecode_bitEncode, decide_eq_true_eq]
  refine ⟨by simp [WellFormed, sparse], id, Function.injective_id, ?_⟩
  suffices h : ∀ u v, FillPath (Graph (sparse n)) id u v → (Graph (sparse n)).Adj u v by
    have hempty : {p : Fin (sparse n).1 × Fin (sparse n).1 |
        ¬ (Graph (sparse n)).Adj p.1 p.2 ∧ FillPath (Graph (sparse n)) id p.1 p.2} = ∅ :=
      Set.eq_empty_of_forall_notMem fun p hp => hp.1 (h p.1 p.2 hp.2)
    rw [hempty, Set.ncard_empty]
    exact Nat.zero_le _
  rintro u v ⟨ws, -, hc, -⟩
  cases ws with
  | nil => exact hc.rel
  | cons w ws =>
    have hw : w.val = 1 := (Prod.mk.inj (List.mem_singleton.mp hc.rel)).2
    have hw' : w.val = 0 := by
      cases ws <;> exact (Prod.mk.inj (List.mem_singleton.mp hc.of_cons.rel)).1
    omega

example : ∃ (p : Polynomial ℕ) (V : List Bool × List Bool → Bool),
    MetaMathlibExt.ComplexityTheory.IsPolyTime V ∧ ∀ n : ℕ,
      (∃ w : List Bool, w.length ≤ p.eval (bitEncode (sparse n)).length ∧
        V (bitEncode (sparse n), w) = true) ∧
      ¬ ∃ w : List Bool, w.length ≤ p.eval (bitEncode (repeated n)).length ∧
        V (bitEncode (repeated n), w) = true := by
  obtain ⟨p, V, hv, h⟩ := directedEliminationOrdering_mem_NP
  refine ⟨p, V, hv, fun n => ⟨(h _).mp (sparse_yes n), fun hw => ?_⟩⟩
  have ha := (h _).mpr hw
  simp [directedEliminationOrderingDec, bitDecode_bitEncode, WellFormed, repeated] at ha

end CSLibExtTest.Complexity.NPComplete.DirectedEliminationOrdering
