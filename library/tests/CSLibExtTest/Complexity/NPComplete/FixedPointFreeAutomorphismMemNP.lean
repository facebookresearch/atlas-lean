/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Complexity.NPComplete.FixedPointFreeAutomorphismMemNP

/-!
# FIXED-POINT-FREE AUTOMORPHISM NP membership tests

The tests decide the edge `0 - 1` with the isolated vertices `2` and `3`, which is accepted, and
the edge `0 - 1` with the isolated vertex `2`, which is rejected. They also check that membership
in NP gives a polynomial-time verifier that, within its length bound, accepts some certificate for
the graph with no vertices and none for the graph with one vertex and no edge.
-/

namespace CSLibExtTest.Complexity.NPComplete.FixedPointFreeAutomorphismMemNP

open MetaMathlibExt.BitstringEncoding
open MetaMathlibExt.Complexity.NPComplete.FixedPointFreeAutomorphism

-- The edge `0 - 1` with the isolated vertices `2` and `3`: swapping `0` with `1` and `2` with `3`
-- moves every vertex.
example : fixedPointFreeAutomorphismDec
    (bitEncode ((4, [(0, 1)]) : FixedPointFreeAutomorphismInstance)) = true := by
  have hw : WellFormed ((4, [(0, 1)]) : FixedPointFreeAutomorphismInstance) := by
    unfold WellFormed
    decide
  have hf : FixedPointFreeAutomorphismFeasible
      ((4, [(0, 1)]) : FixedPointFreeAutomorphismInstance) := by
    refine ⟨⟨(Equiv.swap 0 1).trans (Equiv.swap 2 3), fun {a b} => ?_⟩, ?_⟩
    · change (SimpleGraph.fromRel _).Adj _ _ ↔ (SimpleGraph.fromRel _).Adj _ _
      rw [SimpleGraph.fromRel_adj, SimpleGraph.fromRel_adj]
      revert a b
      decide
    · change ∀ v : Fin 4, Equiv.swap 2 3 (Equiv.swap 0 1 v) ≠ v
      decide
  simp [fixedPointFreeAutomorphismDec, bitDecode_bitEncode, hw, hf]

-- The edge `0 - 1` with the isolated vertex `2`: an automorphism maps `2` to a vertex without
-- neighbours, so it fixes `2`.
example : fixedPointFreeAutomorphismDec
    (bitEncode ((3, [(0, 1)]) : FixedPointFreeAutomorphismInstance)) = false := by
  have hf : ¬FixedPointFreeAutomorphismFeasible
      ((3, [(0, 1)]) : FixedPointFreeAutomorphismInstance) := by
    rintro ⟨f, hf⟩
    have hy : ∃ y, (Graph ((3, [(0, 1)]) : FixedPointFreeAutomorphismInstance)).Adj (f 2) y := by
      simp only [Graph, Cslib.Complexity.Karp.edgeGraph, SimpleGraph.fromRel_adj]
      have h2 := hf 2
      generalize f 2 = z at h2 ⊢
      revert z
      decide
    obtain ⟨y, hy⟩ := hy
    rw [← f.apply_symm_apply y, f.map_adj_iff] at hy
    replace hy := (SimpleGraph.fromRel_adj _ _ _).1 hy
    revert hy
    generalize f.symm y = z
    revert z
    decide
  simp [fixedPointFreeAutomorphismDec, bitDecode_bitEncode, hf]

-- The graph with no vertices: its identity moves every vertex, vacuously.
local notation "noVertex" => ((0, []) : FixedPointFreeAutomorphismInstance)

-- The graph with one vertex and no edge: every automorphism fixes the vertex.
local notation "oneVertex" => ((1, []) : FixedPointFreeAutomorphismInstance)

-- The polynomial-time verifier that NP membership provides tells `noVertex` from `oneVertex`:
-- within its length bound it accepts some certificate for the first and none for the second.
example : ∃ (p : Polynomial ℕ) (V : List Bool × List Bool → Bool),
    MetaMathlibExt.ComplexityTheory.IsPolyTime V ∧
      (∃ w : List Bool, w.length ≤ p.eval (bitEncode noVertex).length ∧
        V (bitEncode noVertex, w) = true) ∧
      ∀ w : List Bool, w.length ≤ p.eval (bitEncode oneVertex).length →
        V (bitEncode oneVertex, w) = false := by
  obtain ⟨p, V, hpoly, hV⟩ := fixedPointFreeAutomorphism_mem_NP
  have hyes : fixedPointFreeAutomorphismDec (bitEncode noVertex) = true := by
    have hw : WellFormed noVertex := by
      unfold WellFormed
      decide
    have hf : FixedPointFreeAutomorphismFeasible noVertex :=
      ⟨SimpleGraph.Iso.refl, fun v => v.elim0⟩
    simp [fixedPointFreeAutomorphismDec, bitDecode_bitEncode, hw, hf]
  have hno : fixedPointFreeAutomorphismDec (bitEncode oneVertex) = false := by
    have hf : ¬FixedPointFreeAutomorphismFeasible oneVertex := by
      rintro ⟨f, hf⟩
      exact hf ⟨0, by decide⟩ (Fin.ext (Nat.lt_one_iff.1 (f ⟨0, by decide⟩).2))
    simp [fixedPointFreeAutomorphismDec, bitDecode_bitEncode, hf]
  refine ⟨p, V, hpoly, (hV _).1 hyes, fun w hw => ?_⟩
  cases hVw : V (bitEncode oneVertex, w)
  · rfl
  · have := (hV _).2 ⟨w, hw, hVw⟩
    rw [hno] at this
    exact absurd this (by decide)

end CSLibExtTest.Complexity.NPComplete.FixedPointFreeAutomorphismMemNP
