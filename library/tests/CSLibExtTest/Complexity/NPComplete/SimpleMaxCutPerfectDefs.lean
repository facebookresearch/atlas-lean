/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import CSLibExt.Complexity.NPComplete.SimpleMaxCutPerfectDefs
import Mathlib.Tactic.FinCases
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.IntervalCases

namespace MetaMathlibExt.Complexity.NPComplete.SimpleMaxCutPerfect

open MetaMathlibExt.BitstringEncoding (bitDecode bitDecode_bitEncode bitEncode)
open MaxCut (MaxCutInstance MaxCutFeasible)
open MathlibExt.Combinatorics.SimpleGraph.PerfectGraphWanted (IsPerfect)

/-- On a decoded instance the decision problem is well-formedness and feasibility. -/
example (i : MaxCutInstance) :
    simpleMaxCutPerfectDec (bitEncode i) = true ↔ WellFormed i ∧ MaxCutFeasible i := by
  simp [simpleMaxCutPerfectDec, bitDecode_bitEncode]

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

/-- Every induced subgraph of a complete graph is complete, so its chromatic number is its clique
number: the triangle is perfect. -/
private theorem tri_isPerfect : IsPerfect (Cslib.Complexity.Karp.edgeGraph 3 [(0, 1), (1, 2), (0,
    2)]) := by
  rw [tri_top]
  intro s
  classical
  rw [show (⊤ : SimpleGraph (Fin 3)) = SimpleGraph.completeGraph (Fin 3) from rfl,
    SimpleGraph.induce_top, SimpleGraph.chromaticNumber_top, SimpleGraph.cliqueNum_top,
    Nat.card_eq_fintype_card]

/-- The triangle is cut by `{0}` in 2 edges: the decision problem
accepts the bound `2`. -/
example : simpleMaxCutPerfectDec (bitEncode ((3, [(0, 1), (1, 2), (0, 2)],
    2) : MaxCutInstance)) = true := by
  have hw : WellFormed ((3, [(0, 1), (1, 2), (0, 2)], 2) : MaxCutInstance) :=
      ⟨by unfold MaxCut.WellFormed; decide, tri_isPerfect, by decide⟩
  have hf : MaxCutFeasible ((3, [(0, 1), (1, 2), (0, 2)], 2) : MaxCutInstance) := ⟨{0}, by decide,
      [(0, 1), (0, 2)], by decide, by decide, by decide⟩
  simp [simpleMaxCutPerfectDec, bitDecode_bitEncode, hw, hf]

/-- No set of vertices cuts 3 edges of the triangle: the decision problem rejects the
bound `3`. -/
example : WellFormed ((3, [(0, 1), (1, 2), (0, 2)], 3) : MaxCutInstance) ∧
    simpleMaxCutPerfectDec (bitEncode ((3, [(0, 1), (1, 2), (0, 2)],
        3) : MaxCutInstance)) = false := by
  have hf : ¬ MaxCutFeasible ((3, [(0, 1), (1, 2), (0, 2)], 3) : MaxCutInstance) :=
      not_maxCut_of_le _ 2 (by decide) (by decide)
  exact ⟨⟨by unfold MaxCut.WellFormed; decide, tri_isPerfect, by decide⟩,
      by simp [simpleMaxCutPerfectDec, bitDecode_bitEncode, hf]⟩

/-- The empty cut meets `K = 0`, but `K` must be positive. -/
example : MaxCutFeasible ((3, [(0, 1), (1, 2), (0, 2)], 0) : MaxCutInstance) ∧ ¬ WellFormed ((3,
    [(0, 1), (1, 2), (0, 2)], 0) : MaxCutInstance) :=
  ⟨maxCut_zero _ _, fun h => absurd h.2.2 (by decide)⟩

/-- The five-cycle is not perfect: it has no triangle, so its clique number is at most `2`, but
being an odd cycle it has no proper `2`-coloring. -/
private theorem pentagon_not_isPerfect :
    ¬ IsPerfect (Cslib.Complexity.Karp.edgeGraph 5 [(0, 1), (1, 2), (2, 3), (3, 4), (4, 0)]) := by
  let : DecidableRel (Cslib.Complexity.Karp.edgeGraph 5 [(0, 1), (1, 2), (2, 3), (3, 4), (4,
      0)]).Adj := fun u v =>
    decidable_of_iff _ (edgeGraph_adj _ _ u v).symm
  intro h
  have hclique : (Cslib.Complexity.Karp.edgeGraph 5 [(0, 1), (1, 2), (2, 3), (3, 4), (4,
      0)]).cliqueNum ≤ 2 := by
    by_contra hc
    obtain ⟨t, ht⟩ := (Cslib.Complexity.Karp.edgeGraph 5 [(0, 1), (1, 2), (2, 3), (3, 4), (4,
        0)]).exists_isNClique_cliqueNum
    have h3 : 3 ≤ t.card := by
      have := ht.card_eq
      omega
    obtain ⟨u, hu, hcard⟩ := Finset.exists_subset_card_eq h3
    have hfree : ∀ u : Finset (Fin 5), u.card = 3 →
        ¬ (Cslib.Complexity.Karp.edgeGraph 5 [(0, 1), (1, 2), (2, 3), (3, 4), (4,
            0)]).IsClique (u : Set (Fin 5)) := by
      decide
    exact hfree u hcard (ht.isClique.subset (by simpa using hu))
  have hcol : ((Cslib.Complexity.Karp.edgeGraph 5 [(0, 1), (1, 2), (2, 3), (3, 4), (4,
      0)]).induce Set.univ).Colorable 2 := by
    rw [← SimpleGraph.chromaticNumber_le_iff_colorable, h Set.univ]
    exact_mod_cast ((Cslib.Complexity.Karp.edgeGraph 5 [(0, 1), (1, 2), (2, 3), (3, 4), (4,
        0)]).cliqueNum_induce_le
      Set.univ).trans hclique
  obtain ⟨c⟩ := hcol
  have hvalid : ∀ u v : Fin 5, (Cslib.Complexity.Karp.edgeGraph 5 [(0, 1), (1, 2), (2, 3), (3, 4),
      (4, 0)]).Adj u v →
      c ⟨u, trivial⟩ ≠ c ⟨v, trivial⟩ := fun u v huv => c.valid huv
  have hodd : ∀ f : Fin 5 → Fin 2, ¬ (f 0 ≠ f 1 ∧ f 1 ≠ f 2 ∧ f 2 ≠ f 3 ∧ f 3 ≠ f 4 ∧
      f 4 ≠ f 0) := by
    decide
  exact hodd (fun v => c ⟨v, trivial⟩) ⟨hvalid 0 1 (by decide), hvalid 1 2 (by decide),
    hvalid 2 3 (by decide), hvalid 3 4 (by decide), hvalid 4 0 (by decide)⟩

/-- The five-cycle is cut by `{0}` in one edge, but it is not perfect: the decision problem rejects
it. -/
example : MaxCutFeasible ((5, [(0, 1), (1, 2), (2, 3), (3, 4), (4, 0)], 1) : MaxCutInstance) ∧
    simpleMaxCutPerfectDec (bitEncode ((5, [(0, 1), (1, 2), (2, 3), (3, 4), (4, 0)],
        1) : MaxCutInstance)) = false := by
  have hw : ¬ WellFormed ((5, [(0, 1), (1, 2), (2, 3), (3, 4), (4, 0)], 1) : MaxCutInstance) :=
      fun h => pentagon_not_isPerfect h.2.1
  exact ⟨⟨{0}, by decide, [(0, 1)], by decide, by decide, by decide⟩,
    by simp [simpleMaxCutPerfectDec, bitDecode_bitEncode, hw]⟩

/-- A lone continuation bit decodes to no instance and is rejected. -/
example : simpleMaxCutPerfectDec [true] = false := by
  have h : bitDecode (α := MaxCutInstance) [true] = none := rfl
  simp [simpleMaxCutPerfectDec, h]

end MetaMathlibExt.Complexity.NPComplete.SimpleMaxCutPerfect
