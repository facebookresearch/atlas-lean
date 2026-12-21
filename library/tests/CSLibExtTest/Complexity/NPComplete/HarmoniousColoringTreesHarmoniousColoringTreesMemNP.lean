/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Complexity.NPComplete.HarmoniousColoringTreesHarmoniousColoringTreesMemNP

/-!
# Certificates for harmonious colorings of a three-vertex path

The second edge is listed backwards. With two colors every proper coloring repeats the
same unordered pair, while three colors suffice.
-/

namespace CSLibExtTest.HarmoniousColoringTrees

open MetaMathlibExt.BitstringEncoding
open MetaMathlibExt.Complexity.NPComplete.HarmoniousColoringTrees
open MetaMathlibExt.Complexity.NPComplete.HarmoniousColoring
  (HarmoniousColoringInstance Graph)

private abbrev path (k : ℕ) : HarmoniousColoringInstance :=
  (3, [(0, 1), (2, 1)], k)

private theorem path_graph (k : ℕ) : Graph (path k) = SimpleGraph.pathGraph 3 := by
  ext u v
  rw [SimpleGraph.pathGraph_adj]
  change (u ≠ v ∧ ((u.val, v.val) ∈ [(0, 1), (2, 1)] ∨
    (v.val, u.val) ∈ [(0, 1), (2, 1)])) ↔ _
  revert u v
  dsimp only [path]
  decide

private theorem three : harmoniousColoringTreesDec (bitEncode (path 3)) = true := by
  simp only [harmoniousColoringTreesDec, bitDecode_bitEncode, decide_eq_true_eq]
  refine ⟨⟨?_, ?_⟩, SimpleGraph.Coloring.mk (fun v => v) (fun h => h.ne), ?_⟩
  · simp [MetaMathlibExt.Complexity.NPComplete.HarmoniousColoring.WellFormed]
  · rw [path_graph]
    exact SimpleGraph.isTree_pathGraph_add_one 2
  · exact fun _ _ _ _ _ _ h => h

private theorem two : harmoniousColoringTreesDec (bitEncode (path 2)) = false := by
  simp only [harmoniousColoringTreesDec, bitDecode_bitEncode, decide_eq_false_iff_not]
  rintro ⟨-, c, hc⟩
  have ha : (Graph (path 2)).Adj 0 1 := by rw [path_graph, SimpleGraph.pathGraph_adj]; decide
  have hb : (Graph (path 2)).Adj 2 1 := by rw [path_graph, SimpleGraph.pathGraph_adj]; decide
  have forced : ∀ a b z : Fin 2, a ≠ b → z ≠ b → a = z := by decide
  have eq := forced _ _ _ (c.valid ha) (c.valid hb)
  have bad := hc 0 1 2 1 ha hb (by rw [eq])
  rcases Sym2.eq_iff.mp bad with ⟨h, -⟩ | ⟨h, -⟩ <;> revert h <;> decide

private def duplicate : HarmoniousColoringInstance := (3, [(0, 1), (0, 1), (2, 1)], 3)

private theorem malformed : harmoniousColoringTreesDec (bitEncode duplicate) = false := by
  simp only [harmoniousColoringTreesDec, bitDecode_bitEncode, decide_eq_false_iff_not]
  rintro ⟨hw, -⟩
  have h := hw.1.1.1
  simp [duplicate] at h

private abbrev disconnected : HarmoniousColoringInstance := (3, [(0, 1)], 3)

private theorem isolated : harmoniousColoringTreesDec (bitEncode disconnected) = false := by
  simp only [harmoniousColoringTreesDec, bitDecode_bitEncode, decide_eq_false_iff_not]
  rintro ⟨hw, -⟩
  have lonely : ∀ v, ¬(Graph disconnected).Adj 2 v := by
    simp [Graph, disconnected, Cslib.Complexity.Karp.edgeGraph, SimpleGraph.fromRel_adj]
  have impossible (v : Fin 3) (hne : v ≠ 2) (w : (Graph disconnected).Walk 2 v) : False := by
    cases w with
    | nil => exact hne rfl
    | cons h _ => exact lonely _ h
  obtain ⟨w⟩ := hw.2.connected (2 : Fin 3) 0
  exact impossible 0 (by decide) w

-- The same polynomial-time verifier must handle the positive and all four negative cases.
example : ∃ (p : Polynomial ℕ) (R : List Bool × List Bool → Bool),
    Cslib.Complexity.IsPolyTime R ∧
      (∃ w : List Bool, w.length ≤ p.eval (bitEncode (path 3)).length ∧
        R (bitEncode (path 3), w)) ∧
      ∀ x ∈ [bitEncode (path 2), bitEncode duplicate, bitEncode disconnected, []],
        ∀ w : List Bool, w.length ≤ p.eval x.length → R (x, w) = false := by
  obtain ⟨p, R, hp, spec⟩ := harmoniousColoringTrees_mem_NP
  refine ⟨p, R, hp, (spec _).mp three, ?_⟩
  intro x hx w hw
  have no : harmoniousColoringTreesDec x = false := by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl
    · exact two
    · exact malformed
    · exact isolated
    · rfl
  exact Bool.eq_false_iff.mpr fun h => Bool.false_ne_true
    (no.symm.trans ((spec x).mpr ⟨w, hw, h⟩))

end CSLibExtTest.HarmoniousColoringTrees
