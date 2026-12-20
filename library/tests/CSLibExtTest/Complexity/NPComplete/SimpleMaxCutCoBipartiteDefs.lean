/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import CSLibExt.Complexity.NPComplete.SimpleMaxCutCoBipartiteDefs
import Mathlib.Tactic.FinCases
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.IntervalCases

namespace MetaMathlibExt.Complexity.NPComplete.SimpleMaxCutCoBipartite

open MetaMathlibExt.BitstringEncoding (bitDecode bitDecode_bitEncode bitEncode)
open MetaMathlibExt.Complexity.NPComplete.MaxCut (MaxCutInstance MaxCutFeasible)

/-- On a decoded instance the decision problem is well-formedness and feasibility. -/
example (i : MaxCutInstance) :
    simpleMaxCutCoBipartiteDec (bitEncode i) = true ↔ WellFormed i ∧
        SimpleMaxCutCoBipartiteFeasible i := by
  simp [simpleMaxCutCoBipartiteDec, bitDecode_bitEncode]

/-- Adjacency in an edge-list graph is membership of either orientation. -/
private theorem edgeGraph_adj (n : ℕ) (es : List (ℕ × ℕ)) (u v : Fin n) :
    (Cslib.Complexity.Karp.edgeGraph n es).Adj u v ↔
      u ≠ v ∧ (((u : ℕ), (v : ℕ)) ∈ es ∨ ((v : ℕ), (u : ℕ)) ∈ es) :=
  SimpleGraph.fromRel_adj _ _ _

/-- A cut is a sublist of the edges that cross `S`, so if no `S` below `n` crosses more than `b`
edges, no bound above `b` is met. -/
private theorem not_maxCut_of_le (i : MaxCutInstance) (b : ℕ)
    (h : ∀ S ∈ (Finset.range i.1).powerset, (i.2.1.filter fun e =>
      decide ((e.1 ∈ S ∧ e.2 ∉ S) ∨ (e.1 ∉ S ∧ e.2 ∈ S))).length ≤ b)
    (hb : b < i.2.2) : ¬ MaxCutFeasible i := by
  rintro ⟨S, hS, cut, hsub, hK, hcross⟩
  have hf := hsub.filter (fun e => decide ((e.1 ∈ S ∧ e.2 ∉ S) ∨ (e.1 ∉ S ∧ e.2 ∈ S)))
  rw [List.filter_eq_self.mpr fun e he => by simpa using hcross e he] at hf
  have := h S (Finset.mem_powerset.mpr fun v hv => Finset.mem_range.mpr (hS v hv))
  have := hf.length_le
  omega

/-- The empty cut meets the bound `0`. -/
private theorem maxCut_zero (n : ℕ) (es : List (ℕ × ℕ)) : MaxCutFeasible ((n, es,
    0) : MaxCutInstance) :=
  ⟨∅, by simp, [], List.nil_sublist _, le_rfl, by simp⟩

/-- The edge-list graph of `[(0, 1), (1, 2), (0, 2)]` on `3` vertices is complete. -/
private theorem tri_top : Cslib.Complexity.Karp.edgeGraph 3 [(0, 1), (1, 2), (0, 2)] = ⊤ := by
  ext u v
  rw [edgeGraph_adj, SimpleGraph.top_adj]
  fin_cases u <;> fin_cases v <;> decide

/-- The complement of the triangle has no edges, so it is bipartite. -/
private theorem tri_coBipartite : (Cslib.Complexity.Karp.edgeGraph 3 [(0, 1), (1, 2), (0,
    2)])ᶜ.IsBipartite := by
  rw [tri_top]
  exact ⟨SimpleGraph.Coloring.mk (fun _ => 0) fun {u v} h => by simp at h⟩

/-- The triangle is cut by `{0}` in 2 edges: the decision problem
accepts the bound `2`. -/
example : simpleMaxCutCoBipartiteDec (bitEncode ((3, [(0, 1), (1, 2), (0, 2)],
    2) : MaxCutInstance)) = true := by
  have hw : WellFormed ((3, [(0, 1), (1, 2), (0, 2)], 2) : MaxCutInstance) :=
      ⟨by unfold MaxCut.WellFormed; decide, tri_coBipartite, by decide⟩
  have hf : SimpleMaxCutCoBipartiteFeasible ((3, [(0, 1), (1, 2), (0, 2)],
      2) : MaxCutInstance) := ⟨{0}, by decide, [(0, 1), (0, 2)], by decide, by decide, by decide⟩
  simp [simpleMaxCutCoBipartiteDec, bitDecode_bitEncode, hw, hf]

/-- No set of vertices cuts 3 edges of the triangle: the decision problem rejects the
bound `3`. -/
example : WellFormed ((3, [(0, 1), (1, 2), (0, 2)], 3) : MaxCutInstance) ∧
    simpleMaxCutCoBipartiteDec (bitEncode ((3, [(0, 1), (1, 2), (0, 2)],
        3) : MaxCutInstance)) = false := by
  have hf : ¬ SimpleMaxCutCoBipartiteFeasible ((3, [(0, 1), (1, 2), (0, 2)],
      3) : MaxCutInstance) := not_maxCut_of_le _ 2 (by decide) (by decide)
  exact ⟨⟨by unfold MaxCut.WellFormed; decide, tri_coBipartite, by decide⟩,
      by simp [simpleMaxCutCoBipartiteDec, bitDecode_bitEncode, hf]⟩

/-- The empty cut meets `K = 0`, but `K` must be positive. -/
example : SimpleMaxCutCoBipartiteFeasible ((3, [(0, 1), (1, 2), (0, 2)], 0) : MaxCutInstance) ∧
    ¬ WellFormed ((3, [(0, 1), (1, 2), (0, 2)], 0) : MaxCutInstance) :=
  ⟨maxCut_zero _ _, fun h => absurd h.2.2 (by decide)⟩

/-- The five-cycle is cut by `{0}` in one edge, but its complement is the odd cycle
`0 - 2 - 4 - 1 - 3 - 0`, which is not bipartite: the decision problem rejects it. -/
example : SimpleMaxCutCoBipartiteFeasible ((5, [(0, 1), (1, 2), (2, 3), (3, 4), (4, 0)],
    1) : MaxCutInstance) ∧
    simpleMaxCutCoBipartiteDec (bitEncode ((5, [(0, 1), (1, 2), (2, 3), (3, 4), (4, 0)],
        1) : MaxCutInstance)) = false := by
  have hw : ¬ WellFormed ((5, [(0, 1), (1, 2), (2, 3), (3, 4), (4, 0)], 1) : MaxCutInstance) := by
    rintro ⟨-, ⟨c⟩, -⟩
    have hv : ∀ u v : Fin 5, u ≠ v → ¬ (Cslib.Complexity.Karp.edgeGraph 5 [(0, 1), (1, 2), (2, 3),
        (3, 4), (4, 0)]).Adj u v →
        c u ≠ c v := fun u v hne hn => c.valid ⟨hne, hn⟩
    have hodd : ∀ f : Fin 5 → Fin 2, ¬ (f 0 ≠ f 2 ∧ f 2 ≠ f 4 ∧ f 4 ≠ f 1 ∧ f 1 ≠ f 3 ∧
        f 3 ≠ f 0) := by decide
    exact hodd c ⟨hv 0 2 (by decide) (by rw [edgeGraph_adj]; decide),
      hv 2 4 (by decide) (by rw [edgeGraph_adj]; decide),
      hv 4 1 (by decide) (by rw [edgeGraph_adj]; decide),
      hv 1 3 (by decide) (by rw [edgeGraph_adj]; decide),
      hv 3 0 (by decide) (by rw [edgeGraph_adj]; decide)⟩
  exact ⟨⟨{0}, by decide, [(0, 1)], by decide, by decide, by decide⟩,
    by simp [simpleMaxCutCoBipartiteDec, bitDecode_bitEncode, hw]⟩

/-- A lone continuation bit decodes to no instance and is rejected. -/
example : simpleMaxCutCoBipartiteDec [true] = false := by
  have h : bitDecode (α := MaxCutInstance) [true] = none := rfl
  simp [simpleMaxCutCoBipartiteDec, h]

end MetaMathlibExt.Complexity.NPComplete.SimpleMaxCutCoBipartite
