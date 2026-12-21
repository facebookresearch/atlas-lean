/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import CSLibExt.Complexity.NPComplete.ChinesePostmanMixedGraphsPlanarDegreeThreeDefs
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.FinCases

namespace MetaMathlibExt.Complexity.NPComplete.ChinesePostmanMixedGraphsPlanarDegreeThree

open MetaMathlibExt.Complexity.NPComplete.ChinesePostmanMixedGraphs
  (ChinesePostmanMixedGraphsInstance ChinesePostmanMixedGraphsFeasible Step stepEnds)
open MetaMathlibExt.BitstringEncoding (bitDecode bitDecode_bitEncode bitEncode)

/-- On a decoded instance the decision problem is well-formedness and feasibility. -/
example (i : ChinesePostmanMixedGraphsInstance) :
    chinesePostmanMixedGraphsPlanarDegreeThreeDec (bitEncode i) = true ↔
      WellFormed i ∧ ChinesePostmanMixedGraphsFeasible i := by
  simp [chinesePostmanMixedGraphsPlanarDegreeThreeDec, bitDecode_bitEncode]

/-- A directed edge `0 → 1` and an undirected edge `{0, 1}`, of lengths `1` and `l`; bound
`B`. -/
private abbrev mixed (l B : ℕ) : ChinesePostmanMixedGraphsInstance :=
  (2, [(0, 1, 1)], [(0, 1, l)], B)

/-- The directed edge `0 → 1` alone; bound `B`. -/
private abbrev oneWay (B : ℕ) : ChinesePostmanMixedGraphsInstance := (2, [(0, 1, 1)], [], B)

/-- `mixedDegree` counts directed and undirected edges at a vertex. -/
example : mixedDegree (mixed 1 2) 0 = 2 ∧ mixedDegree (mixed 1 2) 1 = 2 ∧
    mixedDegree (mixed 1 2) 5 = 0 ∧
    mixedDegree (5, [], [(0, 1, 1), (0, 2, 1), (0, 3, 1), (0, 4, 1)], 1) 0 = 4 := by
  decide

/-- The complete graph on two vertices is planar: it has a single edge. -/
private theorem top_two_isPlanar : (⊤ : SimpleGraph (Fin 2)).IsPlanar := by
  right
  refine ⟨![(0, 0), (1, 0)], ?_, ?_, ?_⟩
  · intro a b h
    fin_cases a <;> fin_cases b <;> simp_all
  · intro v w h
    fin_cases v <;> fin_cases w <;> simp_all
  · intro v w x y h₁ h₂ hne
    fin_cases v <;> fin_cases w <;> fin_cases x <;> fin_cases y <;> simp at h₁ h₂ <;>
      first
      | exact absurd rfl hne
      | exact absurd (Set.pair_comm _ _) hne

/-- The underlying graph of the two parallel edges, or of the one directed edge, is the single
edge `{0, 1}`. -/
private theorem underlying_eq (i : ChinesePostmanMixedGraphsInstance)
    (h : i = mixed 1 2 ∨ i = mixed 1 1 ∨ i = mixed 2 3 ∨ i = oneWay 9) :
    underlyingGraph i = ⊤ := by
  rcases h with rfl | rfl | rfl | rfl <;>
  · ext u v
    simp only [underlyingGraph, Cslib.Complexity.Karp.edgeGraph, SimpleGraph.fromRel_adj,
      SimpleGraph.top_adj]
    fin_cases u <;> fin_cases v <;> decide

/-- The mixed instance with equal lengths `1` is well formed. -/
private theorem mixed_wellFormed (B : ℕ) (hB : B = 2 ∨ B = 1) : WellFormed (mixed 1 B) := by
  have hp : (underlyingGraph (mixed 1 B)).IsPlanar := by
    rcases hB with rfl | rfl
    · exact underlying_eq _ (.inl rfl) ▸ top_two_isPlanar
    · exact underlying_eq _ (.inr (.inl rfl)) ▸ top_two_isPlanar
  rcases hB with rfl | rfl <;>
  · refine ⟨⟨by decide, by decide, by decide, by decide, by decide⟩, ⟨1, by decide⟩, hp,
      fun v => ?_⟩
    unfold mixedDegree
    by_cases h0 : v = 0
    · subst h0; decide
    by_cases h1 : v = 1
    · subst h1; decide
    simp [h0, h1, eq_comm]

/-- Along the directed edge, then back along the undirected edge: length `2`. -/
private theorem mixed_feasible : ChinesePostmanMixedGraphsFeasible (mixed 1 2) :=
  ⟨[(true, 0, false), (false, 0, false)], by decide, by decide, by decide, by decide, by decide,
    by decide⟩

/-- The decision problem accepts the mixed instance with bound `2`. -/
example : chinesePostmanMixedGraphsPlanarDegreeThreeDec (bitEncode (mixed 1 2)) = true := by
  simp [chinesePostmanMixedGraphsPlanarDegreeThreeDec, bitDecode_bitEncode,
    mixed_wellFormed 2 (.inl rfl), mixed_feasible]

/-- Every step of a walk of `oneWay B` runs along the one directed edge, from `0` to `1`. -/
private theorem oneWay_ends (B : ℕ) (u : Step)
    (h : u.2.1 < if u.1 then (oneWay B).2.1.length else (oneWay B).2.2.1.length) :
    stepEnds (oneWay B) u = (0, 1) := by
  obtain ⟨b, j, o⟩ := u
  cases b
  · simp at h
  · simp at h
    subst h
    rfl

/-- The directed edge alone admits no closed walk: every step ends at `1` and starts at `0`. -/
private theorem oneWay_infeasible : ¬ ChinesePostmanMixedGraphsFeasible (oneWay 9) := by
  rintro ⟨walk, hidx, -, hclosed, hdir, -, -⟩
  obtain ⟨s, hs, -, -⟩ := hdir 0 (by decide)
  rcases walk with _ | ⟨a, rest⟩
  · simp at hs
  rw [List.getLast?_eq_some_getLast (List.cons_ne_nil _ _)] at hclosed
  simp only [List.head?_cons, Option.map_some, Option.some.injEq] at hclosed
  rw [oneWay_ends 9 _ (hidx _ (List.getLast_mem _)), oneWay_ends 9 a (hidx a (by simp))]
    at hclosed
  simp at hclosed

/-- It rejects the well-formed one-way instance: a planar graph of degree `1` whose edge's
direction forbids a closed walk. -/
example : WellFormed (oneWay 9) ∧
    chinesePostmanMixedGraphsPlanarDegreeThreeDec (bitEncode (oneWay 9)) = false := by
  refine ⟨⟨⟨by decide, by decide, by decide, by decide, by decide⟩, ⟨1, by decide⟩,
    underlying_eq _ (.inr (.inr (.inr rfl))) ▸ top_two_isPlanar, fun v => ?_⟩, ?_⟩
  · unfold mixedDegree
    exact (List.countP_le_length).trans (by decide)
  · simp [chinesePostmanMixedGraphsPlanarDegreeThreeDec, bitDecode_bitEncode, oneWay_infeasible]

/-- Malformed but feasible: lengths `1` and `2` are not all equal; the walk of length `3`
meets the bound, and the decision problem rejects the instance only through `WellFormed`. -/
example : ChinesePostmanMixedGraphsFeasible (mixed 2 3) ∧ ¬ WellFormed (mixed 2 3) ∧
    chinesePostmanMixedGraphsPlanarDegreeThreeDec (bitEncode (mixed 2 3)) = false := by
  have hw : ¬ WellFormed (mixed 2 3) := by
    rintro ⟨-, ⟨c, hc⟩, -, -⟩
    have a := hc (0, 1, 1) (by simp)
    have b := hc (0, 1, 2) (by simp)
    simp at a b
    omega
  exact ⟨⟨[(true, 0, false), (false, 0, false)], by decide, by decide, by decide, by decide,
    by decide, by decide⟩, hw,
    by simp [chinesePostmanMixedGraphsPlanarDegreeThreeDec, bitDecode_bitEncode, hw]⟩

/-- Malformed: a vertex of degree `4`. -/
example : ¬ WellFormed ((5, [], [(0, 1, 1), (0, 2, 1), (0, 3, 1), (0, 4, 1)], 1) :
    ChinesePostmanMixedGraphsInstance) :=
  fun h => absurd (h.2.2.2 0) (by decide)

/-- A lone continuation bit decodes to no instance and is rejected. -/
example : chinesePostmanMixedGraphsPlanarDegreeThreeDec [true] = false := by
  have h : bitDecode (α := ChinesePostmanMixedGraphsInstance) [true] = none := rfl
  simp [chinesePostmanMixedGraphsPlanarDegreeThreeDec, h]

end MetaMathlibExt.Complexity.NPComplete.ChinesePostmanMixedGraphsPlanarDegreeThree
