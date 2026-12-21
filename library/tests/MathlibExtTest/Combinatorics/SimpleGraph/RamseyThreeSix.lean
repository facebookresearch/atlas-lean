/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Combinatorics.SimpleGraph.RamseyThreeSix
import MathlibExt.Combinatorics.SimpleGraph.RamseyErdosLowerBound
import Mathlib.Combinatorics.SimpleGraph.Clique

open SimpleGraph MathlibExt.Combinatorics.RamseyErdosLowerBound
open MathlibExt.Combinatorics.SimpleGraph.SmallRamseyNumbersWanted

-- Eighteen vertices force an independent six-set under triangle-freeness.
example (G : SimpleGraph (Fin 18)) (ht : G.CliqueFree 3) :
    ∃ S : Finset (Fin 18), G.IsIndepSet S ∧ S.card = 6 := by
  have h : classicalRamsey 3 6 (graphRamsey 3 6) :=
    csInf_mem (s := {n : ℕ | classicalRamsey 3 6 n}) (exists_classicalRamsey 3 6)
  rw [graphRamsey_three_six] at h
  obtain hc | hc := h G
  · exact (hc.not_cliqueFree ht).elim
  · have h6 := hc.not_cliqueFree
    unfold CliqueFree at h6
    push Not at h6
    obtain ⟨S, hs⟩ := h6
    exact ⟨S, G.isClique_compl.mp hs.isClique, hs.card_eq⟩

-- On seventeen vertices there is a graph failing both alternatives simultaneously.
example : ∃ G : SimpleGraph (Fin 17), G.CliqueFree 3 ∧ Gᶜ.CliqueFree 6 := by
  by_contra! hn
  have h : classicalRamsey 3 6 17 := by
    intro G
    rw [← not_cliqueFree_iff_top_isContained, ← not_cliqueFree_iff_top_isContained]
    exact or_iff_not_imp_left.mpr (fun ht => hn G (Classical.not_not.mp ht))
  have hb : graphRamsey 3 6 ≤ 17 := Nat.sInf_le h
  rw [graphRamsey_three_six] at hb
  omega
