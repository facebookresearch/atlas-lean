/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Complexity.NPComplete.SteinerTreeUndirectedPathGraphsDefs
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.FinCases

/-! # Tests for unit-weight Steiner tree on undirected path graphs -/

namespace MetaMathlibExt.Complexity.NPComplete.SteinerTreeUndirectedPathGraphs

open DominatingSetUndirectedPathGraphs (IsUndirectedPathGraph)
open MetaMathlibExt.BitstringEncoding (bitDecode bitDecode_bitEncode bitEncode)
open SteinerTree (SteinerTreeInstance SteinerTreeFeasible)

/-- The decision problem accepts an encoding exactly when the instance is well formed and
feasible. -/
example (i : SteinerTreeInstance) : steinerTreeUndirectedPathGraphsDec (bitEncode i) = true ↔
    WellFormed i ∧ SteinerTreeFeasible i := by
  simp [steinerTreeUndirectedPathGraphsDec, bitDecode_bitEncode]

/-- The path `0, 1, 2` with terminals `0` and `2`, edges of weight `w` and budget `K`. -/
private abbrev path (w K : ℕ) : SteinerTreeInstance := (3, [(0, 1, w), (1, 2, w)], [0, 2], K)

private theorem path_adj (w K : ℕ) (T : List (ℕ × ℕ × ℕ)) (a b : Fin 3) :
    (SteinerTree.Graph (path w K) T).Adj a b ↔
      a ≠ b ∧ ((a.val, b.val) ∈ T.map (fun e => (e.1, e.2.1)) ∨
        (b.val, a.val) ∈ T.map (fun e => (e.1, e.2.1))) := by
  rw [SteinerTree.Graph, Cslib.Complexity.Karp.edgeGraph, SimpleGraph.fromRel_adj]

/-- In the tree with one edge, the vertices `0`, `1`, `2` take the paths `{0}`, `{0, 1}`, `{1}`. -/
private theorem path_isUndirectedPathGraph (w K : ℕ) :
    IsUndirectedPathGraph (SteinerTree.Graph (path w K) (path w K).2.1) := by
  have edge : (⊤ : SimpleGraph (Fin 2)).Adj 0 1 := by simp
  have tree : (⊤ : SimpleGraph (Fin 2)).IsTree := by
    refine ⟨SimpleGraph.connected_top, SimpleGraph.IsAcyclic.of_card_le_two (by simp)⟩
  refine ⟨2, ⊤, tree, ![{0}, {0, 1}, {1}], fun v => ?_, fun u v huv => ?_⟩
  · fin_cases v
    · exact ⟨0, 0, .nil, by simp, by simp⟩
    · exact ⟨0, 1, .cons edge .nil, by simp, by simp⟩
    · exact ⟨1, 1, .nil, by simp, by simp⟩
  · rw [path_adj]
    fin_cases u <;> fin_cases v <;> simp_all

private theorem path_wellFormed {K : ℕ} (hK : 0 < K) : WellFormed (path 1 K) :=
  ⟨by simp [SteinerTree.WellFormed], by simp, path_isUndirectedPathGraph 1 K, Nat.succ_pos _, hK⟩

/-- Both edges of the path fit into the budget `2` and join the terminals. -/
example : steinerTreeUndirectedPathGraphsDec (bitEncode (path 1 2)) = true := by
  have h : SteinerTreeFeasible (path 1 2) := by
    refine ⟨_, List.Sublist.refl _, by decide, by decide, ?_⟩
    have h₁ : (SteinerTree.Graph (path 1 2) (path 1 2).2.1).Adj 0 1 := by simp [path_adj]
    have h₂ : (SteinerTree.Graph (path 1 2) (path 1 2).2.1).Adj 1 2 := by simp [path_adj]
    have h₃ := h₁.reachable.trans h₂.reachable
    intro a ha _ b hb _
    simp only [List.mem_cons, List.not_mem_nil, or_false] at ha hb
    rcases ha with rfl | rfl <;> rcases hb with rfl | rfl
    exacts [.refl _, h₃, h₃.symm, .refl _]
  simp [steinerTreeUndirectedPathGraphsDec, bitDecode_bitEncode, path_wellFormed, h]

/-- One edge does not join the terminals: the well-formed instance with budget `1` is rejected. -/
example : WellFormed (path 1 1) ∧
    steinerTreeUndirectedPathGraphsDec (bitEncode (path 1 1)) = false := by
  have h : ¬ SteinerTreeFeasible (path 1 1) := by
    rintro ⟨T, hT, cost, -, join⟩
    have reach := join 0 (by decide) (by decide) 2 (by decide) (by decide)
    obtain ⟨a, ha⟩ := (SimpleGraph.mem_support _).mp
      (SimpleGraph.mem_support_of_reachable (by decide) reach)
    obtain ⟨b, hb⟩ := (SimpleGraph.mem_support _).mp
      (SimpleGraph.mem_support_of_reachable (by decide) reach.symm)
    rw [path_adj] at ha hb
    have cases : T ∈ (path 1 1).2.1.sublists := List.mem_sublists.mpr hT
    simp only [List.sublists_cons, List.sublists_nil] at cases
    simp at cases
    rcases cases with rfl | rfl | rfl | rfl <;> simp at cost <;>
      fin_cases a <;> fin_cases b <;> simp_all
  exact ⟨path_wellFormed (by decide), by
    simp [steinerTreeUndirectedPathGraphsDec, bitDecode_bitEncode, h]⟩

/-- Every edge must have weight `1`. -/
example : steinerTreeUndirectedPathGraphsDec (bitEncode (path 2 4)) = false := by
  have h : ¬ WellFormed (path 2 4) := fun h => absurd h.2.1 (by decide)
  simp [steinerTreeUndirectedPathGraphsDec, bitDecode_bitEncode, h]

/-- A lone continuation bit is a truncated instance encoding. -/
example : steinerTreeUndirectedPathGraphsDec [true] = false := by
  have h : bitDecode (α := SteinerTreeInstance) [true] = none := rfl
  simp [steinerTreeUndirectedPathGraphsDec, h]

end MetaMathlibExt.Complexity.NPComplete.SteinerTreeUndirectedPathGraphs
