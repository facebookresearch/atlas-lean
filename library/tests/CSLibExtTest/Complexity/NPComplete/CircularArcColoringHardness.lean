/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import all CSLibExt.Complexity.NPComplete.CircularArcColoringHardness
import CSLibExt.Computability.Complexity.DenseToBinary

/-!
# Tests for the reduction to circular-arc coloring
-/

namespace CSLibExtTest.Complexity.NPComplete.CircularArcColoringHardness

open Cslib.CookLevin
open MetaMathlibExt.Complexity.NPComplete MetaMathlibExt.Complexity.NPComplete.CircularArcColoring

example : Cslib.Complexity.PolyManyOneRed satDec circularArcColoringDec :=
  satDec_polyManyOneRed_circularArcColoring

-- The reduction keeps a satisfiable formula and rejects an unsatisfiable one.
example : ∃ f : List Bool → List Bool, Cslib.Complexity.IsPolyTime f ∧
    circularArcColoringDec (f (encodeCNF [[(0, true)]])) = true ∧
    circularArcColoringDec (f (encodeCNF [[(0, true)], [(0, false)]])) = false := by
  obtain ⟨f, hf, h⟩ := satDec_polyManyOneRed_circularArcColoring
  refine ⟨f, hf, ?_, ?_⟩
  · rw [← h, Cslib.Complexity.DenseSAT.ToBinary.satDec_encodeCNF]
    exact ⟨fun _ => true, by simp⟩
  · rw [← h, Bool.eq_false_iff, ne_eq, Cslib.Complexity.DenseSAT.ToBinary.satDec_encodeCNF]
    rintro ⟨v, hv⟩
    obtain ⟨x, b, hx, hb⟩ := hv [(0, true)] (by simp)
    obtain ⟨y, c, hy, hc⟩ := hv [(0, false)] (by simp)
    simp only [List.mem_singleton, Prod.mk.injEq] at hx hy
    obtain ⟨rfl, rfl⟩ := hx
    obtain ⟨rfl, rfl⟩ := hy
    simp_all

-- One lane and one step without an exchange: the wrap arc ends at the lane's relay.
example : relayInst 1 1 (fun b => b) (fun _ _ => false) = (4, [(3, 1), (2, 2)], 1) := rfl

-- Two lanes exchanged by the wiring, both in the only step.
example : relayInst 2 1 (fun b => 1 - b) (fun _ _ => true) =
    (6, [(5, 0), (1, 3), (4, 0), (1, 4)], 2) := rfl

-- Padding adds the vertices `n`, `n + 1` and the edge between them.
example : padE (Cslib.Complexity.Karp.encodeE 1 [(0, 0)]) =
    Cslib.Complexity.Karp.encodeE 3 [(0, 0), (1, 2)] := by
  decide

-- An exchange of two lanes is impossible when the only step contains no lane.
example : ¬ CircularArcColoringFeasible (relayInst 2 1 (fun b => [1, 0].getD b 0)
    (fun j k => decide (j ∈ ([[]] : List (List ℕ)).getD k []))) := by
  intro h
  have hw : PermutationGeneration.WellFormed ([1, 0], [[]]) := by
    unfold PermutationGeneration.WellFormed
    decide
  obtain ⟨τ, hfix, hfold⟩ := (wppsg_iff hw).mpr h
  have h0 := hfold 0
  have hτ : (τ 0) 0 = 0 := hfix 0 0 (by simp)
  simp [hτ] at h0

end CSLibExtTest.Complexity.NPComplete.CircularArcColoringHardness
