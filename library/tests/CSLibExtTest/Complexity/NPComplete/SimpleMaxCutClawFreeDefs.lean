/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import CSLibExt.Complexity.NPComplete.SimpleMaxCutClawFreeDefs
import Mathlib.Tactic.FinCases
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.IntervalCases

namespace MetaMathlibExt.Complexity.NPComplete.SimpleMaxCutClawFree

open MetaMathlibExt.BitstringEncoding (bitDecode bitDecode_bitEncode bitEncode)
open MaxCut (MaxCutInstance MaxCutFeasible)

/-- On a decoded instance the decision problem is well-formedness and feasibility. -/
example (i : MaxCutInstance) :
    simpleMaxCutClawFreeDec (bitEncode i) = true ↔ WellFormed i ∧ MaxCutFeasible i := by
  simp [simpleMaxCutClawFreeDec, bitDecode_bitEncode]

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

/-- A claw needs four distinct vertices, so a graph on three vertices is claw-free. -/
private theorem clawFree_three (es : List (ℕ × ℕ)) :
    (Cslib.Complexity.Karp.edgeGraph 3 es).IsClawFree := by
  rintro ⟨c, l₁, l₂, l₃, h₁, h₂, h₃, h₄, h₅, h₆, -⟩
  fin_cases c <;> fin_cases l₁ <;> fin_cases l₂ <;> fin_cases l₃ <;> simp_all

/-- The triangle is cut by `{0}` in 2 edges: the decision problem
accepts the bound `2`. -/
example : simpleMaxCutClawFreeDec (bitEncode ((3, [(0, 1), (1, 2), (0, 2)],
    2) : MaxCutInstance)) = true := by
  have hw : WellFormed ((3, [(0, 1), (1, 2), (0, 2)], 2) : MaxCutInstance) :=
      ⟨by unfold MaxCut.WellFormed; decide, clawFree_three _, by decide⟩
  have hf : MaxCutFeasible ((3, [(0, 1), (1, 2), (0, 2)], 2) : MaxCutInstance) := ⟨{0}, by decide,
      [(0, 1), (0, 2)], by decide, by decide, by decide⟩
  simp [simpleMaxCutClawFreeDec, bitDecode_bitEncode, hw, hf]

/-- No set of vertices cuts 3 edges of the triangle: the decision problem rejects the
bound `3`. -/
example : WellFormed ((3, [(0, 1), (1, 2), (0, 2)], 3) : MaxCutInstance) ∧
    simpleMaxCutClawFreeDec (bitEncode ((3, [(0, 1), (1, 2), (0, 2)],
        3) : MaxCutInstance)) = false := by
  have hf : ¬ MaxCutFeasible ((3, [(0, 1), (1, 2), (0, 2)], 3) : MaxCutInstance) :=
      not_maxCut_of_le _ 2 (by decide) (by decide)
  exact ⟨⟨by unfold MaxCut.WellFormed; decide, clawFree_three _, by decide⟩,
      by simp [simpleMaxCutClawFreeDec, bitDecode_bitEncode, hf]⟩

/-- The empty cut meets `K = 0`, but `K` must be positive. -/
example : MaxCutFeasible ((3, [(0, 1), (1, 2), (0, 2)], 0) : MaxCutInstance) ∧ ¬ WellFormed ((3,
    [(0, 1), (1, 2), (0, 2)], 0) : MaxCutInstance) :=
  ⟨maxCut_zero _ _, fun h => absurd h.2.2 (by decide)⟩

/-- The claw: centre `0` and leaves `1, 2, 3`. -/
private abbrev claw : MaxCutInstance := (4, [(0, 1), (0, 2), (0, 3)], 3)

/-- The claw is cut by `{0}` in all three edges, but it is a claw: the decision problem rejects
it. -/
example : MaxCutFeasible claw ∧ simpleMaxCutClawFreeDec (bitEncode claw) = false := by
  have hw : ¬ WellFormed claw := fun h => h.2.1 ⟨0, 1, 2, 3, by decide, by decide, by decide,
    by decide, by decide, by decide, (edgeGraph_adj _ _ _ _).2 (by decide),
    (edgeGraph_adj _ _ _ _).2 (by decide), (edgeGraph_adj _ _ _ _).2 (by decide),
    by rw [edgeGraph_adj]; decide, by rw [edgeGraph_adj]; decide, by rw [edgeGraph_adj]; decide⟩
  exact ⟨⟨{0}, by decide, [(0, 1), (0, 2), (0, 3)], by decide, by decide, by decide⟩,
    by simp [simpleMaxCutClawFreeDec, bitDecode_bitEncode, hw]⟩

/-- A lone continuation bit decodes to no instance and is rejected. -/
example : simpleMaxCutClawFreeDec [true] = false := by
  have h : bitDecode (α := MaxCutInstance) [true] = none := rfl
  simp [simpleMaxCutClawFreeDec, h]

end MetaMathlibExt.Complexity.NPComplete.SimpleMaxCutClawFree
