/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.Combinatorics.SimpleGraph.RamseyThreeSeven
import MathlibExt.Combinatorics.SimpleGraph.RamseyThreeSeven.Checker
import MathlibExt.Combinatorics.SimpleGraph.RamseyErdosLowerBound

/-!
These tests check that 22 vertices do not suffice, every triangle-free graph on 23 vertices has
seven independent vertices, and `checkCore` returns `true` on the empty core.
-/

open SimpleGraph MathlibExt.Combinatorics.RamseyErdosLowerBound
open MathlibExt.Combinatorics.SimpleGraph.SmallRamseyNumbersWanted
open MathlibExt.Combinatorics.SimpleGraph.RamseyThreeSeven.Certificate (checkCore)

example : checkCore #[] = true := by decide +kernel

-- At the threshold, every triangle-free graph has seven independent vertices.
example (G : SimpleGraph (Fin 23)) (ht : G.CliqueFree 3) :
    ∃ s : Finset (Fin 23), s.card = 7 ∧ G.IsIndepSet s := by
  have h := Nat.sInf_mem (s := {n | classicalRamsey 3 7 n}) (exists_classicalRamsey 3 7)
  change classicalRamsey 3 7 (graphRamsey 3 7) at h
  rw [graphRamsey_three_seven] at h
  obtain hc | hc := h G
  · exact (hc.not_cliqueFree ht).elim
  · have hn := hc.not_cliqueFree
    unfold CliqueFree at hn
    push Not at hn
    obtain ⟨s, hs⟩ := hn
    exact ⟨s, hs.card_eq, G.isClique_compl.mp hs.isClique⟩

-- The threshold is sharp: the forcing property fails one vertex below it.
example : ¬ classicalRamsey 3 7 22 := by
  intro h
  have hl : graphRamsey 3 7 ≤ 22 := Nat.sInf_le h
  rw [graphRamsey_three_seven] at hl
  omega
