/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import CSLibExt.Complexity.NPComplete.MinimumCutLinearArrangementWeightedTrees
import Mathlib.Data.List.Permutation
import Mathlib.Combinatorics.SimpleGraph.Star
import Mathlib.Tactic.FinCases

/-! # Concrete weighted tree layouts -/

open MetaMathlibExt.Complexity.NPComplete.MinimumCutLinearArrangementWeightedTrees

example : WellFormed (3, [((0, 1), 2), ((0, 2), 3)], 3) ∧
    MinimumCutLinearArrangementWeightedTreesFeasible
      (3, [((0, 1), 2), ((0, 2), 3)], 3) := by
  constructor
  · have hg : Graph (3, [((0, 1), 2), ((0, 2), 3)], 3) =
        SimpleGraph.starGraph (0 : Fin 3) := by
      apply SimpleGraph.ext
      funext x y
      apply propext
      simp only [Graph, Cslib.Complexity.Karp.edgeGraph, SimpleGraph.fromRel_adj,
        SimpleGraph.starGraph_adj, List.map_cons, List.map_nil]
      fin_cases x <;> fin_cases y <;> decide
    refine ⟨⟨by decide, by decide⟩, ?_, by decide, by decide⟩
    rw [hg]
    exact SimpleGraph.isTree_starGraph _
  · refine ⟨[1, 0, 2], ?_, ?_⟩
    · decide
    · intro j hj
      have : j = 0 ∨ j = 1 := by omega
      rcases this with rfl | rfl <;> decide

example : ∃ f : List Bool → List Bool, Cslib.Complexity.IsPolyTime f ∧
    minimumCutLinearArrangementWeightedTreesDec
      (f (Cslib.CookLevin.encodeCNF [[(0, true), (1, false)], [(1, true)]])) = true ∧
    minimumCutLinearArrangementWeightedTreesDec
      (f (Cslib.CookLevin.encodeCNF [[(0, true)], [(0, false)]])) = false ∧
    minimumCutLinearArrangementWeightedTreesDec (f []) = false := by
  classical
  obtain ⟨f, hf, hcorrect⟩ := satDec_polyManyOneRed_minimumCutLinearArrangementWeightedTrees
  refine ⟨f, hf, ?_, ?_, ?_⟩
  · rw [← hcorrect]
    have hs : Cslib.CookLevin.IsSATEncoded
        (Cslib.CookLevin.encodeCNF [[(0, true), (1, false)], [(1, true)]]) := by
      refine ⟨_, rfl, fun _ => true, ?_⟩
      intro C hC
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hC
      rcases hC with rfl | rfl
      · exact ⟨0, true, by simp, rfl⟩
      · exact ⟨1, true, by simp, rfl⟩
    simp [Cslib.CookLevin.satDec, Cslib.CookLevin.SATLang, hs]
  · rw [← hcorrect]
    have hs : ¬ Cslib.CookLevin.IsSATEncoded
        (Cslib.CookLevin.encodeCNF [[(0, true)], [(0, false)]]) := by
      rintro ⟨φ, he, v, hv⟩
      have hφ := Cslib.CookLevin.encodeCNF_injective he
      subst φ
      obtain ⟨x, b, hb, he⟩ := hv [(0, true)] (by simp)
      obtain ⟨y, c, hc, hf⟩ := hv [(0, false)] (by simp)
      simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hb hc
      rcases hb with ⟨rfl, rfl⟩
      rcases hc with ⟨rfl, rfl⟩
      rw [he] at hf
      contradiction
    simp [Cslib.CookLevin.satDec, Cslib.CookLevin.SATLang, hs]
  · rw [← hcorrect]
    have hs : ¬ Cslib.CookLevin.IsSATEncoded [] := by
      rintro ⟨φ, he, _⟩
      simp [Cslib.CookLevin.encodeCNF] at he
    simp [Cslib.CookLevin.satDec, Cslib.CookLevin.SATLang, hs]

example : ¬ WellFormed (3, [((0, 1), 2), ((0, 2), 3)], 0) := by
  simp [WellFormed]

example : ¬ MinimumCutLinearArrangementWeightedTreesFeasible
    (2, [((0, 1), 4)], 3) := by
  rintro ⟨p, hp, hc⟩
  have hp' : p.Perm [0, 1] := by
    simpa only [List.range_succ, List.range_zero, List.cons_append, List.nil_append] using hp
  have hcases : p = [0, 1] ∨ p = [1, 0] := by
    exact List.perm_pair.mp hp'
  rcases hcases with rfl | rfl <;> have h := hc 0 (by decide) <;> simp at h
