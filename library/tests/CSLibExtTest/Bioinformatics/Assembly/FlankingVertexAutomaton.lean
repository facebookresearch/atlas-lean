/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Bioinformatics.Assembly.FlankingVertexAutomaton

/-!
# Tests for flanking vertices and the vertex-side state automaton

Concrete checks over the DNA bases `A, C, G, T`, encoded as `0, 1, 2, 3 : Fin 4` with the
complement `dnaComplement` (`A ↔ T`, `C ↔ G`). The automaton is run on explicit input lists:
first configurations, transitions of `single` and `multi` sides, the configuration of a symbol
list, acceptance, and the side projections. The graph checks use the example of Figure 1 of the
source, `S = {CGACATGTCTTAG, GCTCTTAG}` with `k = 3`: sides of signed `k`-mers, incidence and
joining of darts, the edges at a side, sentinel sides and their `ε` edges, degrees, the flanking
conditions (including the loop `CATG` at the front of `ATG`, which joins that side to itself),
extension windows, edges and neighbours, the input pairs of occurrences, the records and inputs of
the pass, the state table and the final states of all ten vertices. A short sequence shows that a
sequence shorter than `k` adds no `ε` edge.
-/

@[expose] public section

namespace CSLibExtTest.Bioinformatics.Assembly.FlankingVertexAutomaton

open Cslib.Bioinformatics.Assembly.FlankingVertexAutomaton
open Cslib.Bioinformatics.Assembly.BidirectedDeBruijn (dnaComplement edges vertices Dart Endpt)

/-! ### The vertex automaton -/

example : SideState.init (some (2 : Fin 4)) = .single 2 := by decide

example : SideState.init (none : Option (Fin 4)) = .multi := by decide

example : (SideState.single (1 : Fin 4)).step (some 1) = .single 1 := by decide

example : (SideState.single (1 : Fin 4)).step (some 2) = .multi := by decide

example : (SideState.single (1 : Fin 4)).step none = .multi := by decide

example : (SideState.multi : SideState (Fin 4)).step (some 1) = .multi := by decide

-- From `unvisited`, the front and back symbols set the front and back sides.
example : step (.unvisited : VertexState (Fin 4)) (some 1, none) = .visited (.single 1) .multi := by
  decide

example : step (.unvisited : VertexState (Fin 4)) (none, some 2) = .visited .multi (.single 2) := by
  decide

example : step (.visited (.single 1) (.single 3) : VertexState (Fin 4)) (some 1, some 0) =
    .visited (.single 1) .multi := by
  decide

example : step (.visited (.single 1) (.single 3) : VertexState (Fin 4)) (some 2, some 3) =
    .visited .multi (.single 3) := by
  decide

example : vertexDFA.eval ([] : List (Option (Fin 4) × Option (Fin 4))) = .unvisited := by decide

example : vertexDFA.eval [((some 1 : Option (Fin 4)), some 2), (some 1, some 2)] =
    .visited (.single 1) (.single 2) := by
  decide

example : vertexDFA.eval [((some 1 : Option (Fin 4)), none), (some 1, some 3), (some 0, some 3)] =
    .visited .multi .multi := by
  decide

example : vertexDFA.eval [((some 0 : Option (Fin 4)), some 3), (some 0, some 1)] =
    .visited (.single 0) .multi := by
  decide

example : (.unvisited : VertexState (Fin 4)) ∉ vertexDFA.accept := by decide

example : (.visited .multi (.single 2) : VertexState (Fin 4)) ∈ vertexDFA.accept := by decide

example : summary ([] : List (Option (Fin 4))) = .multi := by decide

example : summary [(some 2 : Option (Fin 4))] = .single 2 := by decide

example : summary [(some 1 : Option (Fin 4)), some 1, some 1] = .single 1 := by decide

example : summary [(some 1 : Option (Fin 4)), some 2] = .multi := by decide

example : summary [(some 1 : Option (Fin 4)), none] = .multi := by decide

example : summary [(none : Option (Fin 4)), some 1] = .multi := by decide

example : Side.pick .front ((some 1 : Option (Fin 4)), some 2) = some 1 := by decide

example : Side.pick .back ((some 1 : Option (Fin 4)), some 2) = some 2 := by decide

example : (VertexState.visited (.single 1) .multi : VertexState (Fin 4)).side .front =
    some (.single 1) := by
  decide

example : (VertexState.visited (.single 1) .multi : VertexState (Fin 4)).side .back =
    some .multi := by
  decide

example : (VertexState.unvisited : VertexState (Fin 4)).side .back = none := by decide

example : SideState.equivOption (SideState.single (2 : Fin 4)) = some 2 := by decide

example : SideState.equivOption (SideState.multi : SideState (Fin 4)) = none := by decide

example : VertexState.equivOption (VertexState.unvisited : VertexState (Fin 4)) = none := by
  decide

example : VertexState.equivOption (VertexState.visited (.single 3) .multi : VertexState (Fin 4)) =
    some (.single 3, .multi) := by
  decide

example : Fintype.card (SideState (Fin 4)) = 5 := by decide

example : Fintype.card (VertexState (Fin 4)) = 26 := by decide

example : (Finset.univ.filter (· ∈ (vertexDFA (α := Fin 4)).accept)).card = 25 := by decide

/-! ### The graph of Figure 1 -/

/-- **Figure 1 sequences.** The two sequences `CGACATGTCTTAG` and `GCTCTTAG` of the example in
Figure 1 of the source, with `k = 3`, encoded with `A, C, G, T` as `0, 1, 2, 3 : Fin 4`.

Source: Khan and Patro (2021), doi:10.1093/bioinformatics/btab309, Figure 1. -/
def fig1 : List (List (Fin 4)) :=
  [[1, 2, 0, 1, 0, 3, 2, 3, 1, 3, 3, 0, 2], [2, 1, 3, 1, 3, 3, 0, 2]]

/-- **Flanking conditions through the two slots.** The flanking conditions with the joined side
read off the two slots of each edge, which makes them decidable.

Source: Khan and Patro (2021), doi:10.1093/bioinformatics/btab309, Section 4.2. -/
theorem isFlankingSide_iff_slots {α : Type*} [LinearOrder α] {c : α → α} {k : ℕ}
    {S : List (List α)} {v : List α} {σ : Side} :
    IsFlankingSide c k S v σ ↔ 1 < degree c k S v σ ∨ (degree c k S v σ = 1 ∧
      ∀ d ∈ sideEdges c k S v σ,
        ((ofLex (ofLex d).1).1 = v ∧ exitSide (ofLex d).1 = σ →
          1 < degree c k S (ofLex (ofLex d).2).1 (entrySide (ofLex d).2)) ∧
        ((ofLex (ofLex d).2).1 = v ∧ entrySide (ofLex d).2 = σ →
          1 < degree c k S (ofLex (ofLex d).1).1 (exitSide (ofLex d).1))) := by
  unfold IsFlankingSide Joins
  refine or_congr Iff.rfl (and_congr Iff.rfl (forall₂_congr fun d _ => ?_))
  constructor
  · intro h
    exact ⟨fun h1 => h _ _ (Or.inl ⟨h1.1, h1.2, rfl, rfl⟩),
      fun h2 => h _ _ (Or.inr ⟨h2.1, h2.2, rfl, rfl⟩)⟩
  · rintro ⟨h1, h2⟩ u τ (⟨a, b, rfl, rfl⟩ | ⟨a, b, rfl, rfl⟩)
    · exact h1 ⟨a, b⟩
    · exact h2 ⟨a, b⟩

/-- **The edge `ACAT`.** The stored dart of the edge of `ACAT` and of its reverse complement
`ATGT`: from the canonical `ACA` to the reverse-complemented `CAT` of `ATG`.

Source: Khan and Patro (2021), doi:10.1093/bioinformatics/btab309, Figure 1. -/
def edgeACAT : Dart (Fin 4) := toLex (toLex ([0, 1, 0], false), toLex ([0, 3, 2], true))

/-- **The loop `CATG`.** The stored dart of the loop of `CATG` at `ATG`: from the
reverse-complemented `CAT` of `ATG` to `ATG`, joining the front side of `ATG` to itself.

Source: Khan and Patro (2021), doi:10.1093/bioinformatics/btab309, Figure 1. -/
def loopATG : Dart (Fin 4) := toLex (toLex ([0, 3, 2], true), toLex ([0, 3, 2], false))

example : exitSide (toLex ([0, 1, 0], false) : Endpt (Fin 4)) = .back := by decide

example : exitSide (toLex ([0, 1, 0], true) : Endpt (Fin 4)) = .front := by decide

example : entrySide (toLex ([0, 1, 0], false) : Endpt (Fin 4)) = .front := by decide

example : entrySide (toLex ([0, 1, 0], true) : Endpt (Fin 4)) = .back := by decide

-- `ACAT` leaves `ACA` through its back side and enters `ATG` through its back side.
example : IsIncident edgeACAT [0, 1, 0] .back := by decide

example : IsIncident edgeACAT [0, 3, 2] .back := by decide

example : ¬ IsIncident edgeACAT [0, 3, 2] .front := by decide

example : ¬ IsIncident edgeACAT [0, 1, 0] .front := by decide

example : IsIncident loopATG [0, 3, 2] .front := by decide

example : ¬ IsIncident loopATG [0, 3, 2] .back := by decide

example : Joins edgeACAT [0, 3, 2] .back [0, 1, 0] .back := by decide

example : Joins edgeACAT [0, 1, 0] .back [0, 3, 2] .back := by decide

example : ¬ Joins edgeACAT [0, 3, 2] .back [0, 1, 0] .front := by decide

example : ¬ Joins edgeACAT [0, 3, 2] .back [0, 3, 2] .back := by decide

example : Joins loopATG [0, 3, 2] .front [0, 3, 2] .front := by decide

example : (sideEdges dnaComplement 3 fig1 [2, 0, 1] .front).card = 2 := by
  simp only [sideEdges, edges, Finset.sort_toFinset]
  decide

example : (sideEdges dnaComplement 3 fig1 [0, 2, 0] .back).card = 2 := by
  simp only [sideEdges, edges, Finset.sort_toFinset]
  decide

example : sideEdges dnaComplement 3 fig1 [1, 3, 0] .front = ∅ := by
  simp only [sideEdges, edges, Finset.sort_toFinset]
  decide

example : sideEdges dnaComplement 3 fig1 [0, 3, 2] .front = {loopATG} := by
  simp only [sideEdges, edges, Finset.sort_toFinset]
  decide

example : sideEdges dnaComplement 3 fig1 [0, 1, 0] .back = {edgeACAT} := by
  simp only [sideEdges, edges, Finset.sort_toFinset]
  decide

example : startSide dnaComplement 3 [1, 2, 0, 1, 0, 3, 2, 3, 1, 3, 3, 0, 2] =
    ([1, 2, 0], .front) := by
  decide

example : endSide dnaComplement 3 [1, 2, 0, 1, 0, 3, 2, 3, 1, 3, 3, 0, 2] =
    ([1, 3, 0], .front) := by
  decide

example : startSide dnaComplement 3 [2, 1, 3, 1, 3, 3, 0, 2] = ([0, 2, 1], .back) := by decide

example : endSide dnaComplement 3 [2, 1, 3, 1, 3, 3, 0, 2] = ([1, 3, 0], .front) := by decide

-- Both sequences end at the front side of `CTA`, through `TAG`.
example : epsCount dnaComplement 3 fig1 [1, 3, 0] .front = 2 := by decide

example : epsCount dnaComplement 3 fig1 [0, 2, 1] .back = 1 := by decide

example : epsCount dnaComplement 3 fig1 [1, 2, 0] .front = 1 := by decide

example : epsCount dnaComplement 3 fig1 [1, 2, 0] .back = 0 := by decide

example : epsCount dnaComplement 3 fig1 [1, 3, 0] .back = 0 := by decide

-- `ACGT` starts with the canonical `ACG` and ends with its reverse complement `CGT`: both of its
-- `ε` edges are at the front side of `ACG`.
example : epsCount dnaComplement 3 [[0, 1, 2, 3]] [0, 1, 2] .front = 2 := by decide

example : epsCount dnaComplement 3 [[0, 1, 2, 3]] [0, 1, 2] .back = 0 := by decide

-- A sequence shorter than `k` has no `k`-mer, hence no sentinel side.
example : epsCount dnaComplement 3 [[0, 1]] [0, 1] .front = 0 := by decide

example : epsCount dnaComplement 3 [[0, 1]] [0, 1] .back = 0 := by decide

-- A sequence of exactly `k` letters starts and ends at its only `k`-mer: one `ε` edge on each side.
example : epsCount dnaComplement 3 [[0, 1, 2]] [0, 1, 2] .front = 1 := by decide

example : epsCount dnaComplement 3 [[0, 1, 2]] [0, 1, 2] .back = 1 := by decide

example : degree dnaComplement 3 fig1 [0, 2, 0] .back = 2 := by
  simp only [degree, sideEdges, edges, Finset.sort_toFinset]
  decide

example : degree dnaComplement 3 fig1 [1, 3, 0] .front = 2 := by
  simp only [degree, sideEdges, edges, Finset.sort_toFinset]
  decide

example : degree dnaComplement 3 fig1 [0, 3, 2] .front = 1 := by
  simp only [degree, sideEdges, edges, Finset.sort_toFinset]
  decide

example : degree dnaComplement 3 fig1 [0, 2, 1] .back = 1 := by
  simp only [degree, sideEdges, edges, Finset.sort_toFinset]
  decide

-- The front side of `GAC`: two edges.
example : IsFlankingSide dnaComplement 3 fig1 [2, 0, 1] .front := by
  rw [isFlankingSide_iff_slots]
  simp only [degree, sideEdges, edges, Finset.sort_toFinset]
  decide

-- The front side of `CTA`: two `ε` edges.
example : IsFlankingSide dnaComplement 3 fig1 [1, 3, 0] .front := by
  rw [isFlankingSide_iff_slots]
  simp only [degree, sideEdges, edges, Finset.sort_toFinset]
  decide

-- The back side of `AGC`: one `ε` edge.
example : IsFlankingSide dnaComplement 3 fig1 [0, 2, 1] .back := by
  rw [isFlankingSide_iff_slots]
  simp only [degree, sideEdges, edges, Finset.sort_toFinset]
  decide

-- The back side of `CGA`: one edge, to the front side of `GAC`, which has two.
example : IsFlankingSide dnaComplement 3 fig1 [1, 2, 0] .back := by
  rw [isFlankingSide_iff_slots]
  simp only [degree, sideEdges, edges, Finset.sort_toFinset]
  decide

-- The back side of `CTC`: one edge, to the back side of `AGA`, which has two.
example : IsFlankingSide dnaComplement 3 fig1 [1, 3, 1] .back := by
  rw [isFlankingSide_iff_slots]
  simp only [degree, sideEdges, edges, Finset.sort_toFinset]
  decide

-- The front side of `ATG`: its only edge is the loop `CATG` back to the same side.
example : ¬ IsFlankingSide dnaComplement 3 fig1 [0, 3, 2] .front := by
  rw [isFlankingSide_iff_slots]
  simp only [degree, sideEdges, edges, Finset.sort_toFinset]
  decide

-- The front side of `ACA`: one edge, to a side with one edge.
example : ¬ IsFlankingSide dnaComplement 3 fig1 [0, 1, 0] .front := by
  rw [isFlankingSide_iff_slots]
  simp only [degree, sideEdges, edges, Finset.sort_toFinset]
  decide

-- The back side of `ACA`: one edge, to the back side of `ATG`, which has one.
example : ¬ IsFlankingSide dnaComplement 3 fig1 [0, 1, 0] .back := by
  rw [isFlankingSide_iff_slots]
  simp only [degree, sideEdges, edges, Finset.sort_toFinset]
  decide

-- The back side of `TAA`: one edge, to a side with one edge.
example : ¬ IsFlankingSide dnaComplement 3 fig1 [3, 0, 0] .back := by
  rw [isFlankingSide_iff_slots]
  simp only [degree, sideEdges, edges, Finset.sort_toFinset]
  decide

-- `AAA` is no vertex: it has no edge and no `ε` edge, so neither condition holds.
example : ¬ IsFlankingSide dnaComplement 3 fig1 [0, 0, 0] .front := by
  rw [isFlankingSide_iff_slots]
  simp only [degree, sideEdges, edges, Finset.sort_toFinset]
  decide

example : extWindow ([0, 1, 2] : List (Fin 4)) .front 3 = [3, 0, 1, 2] := by decide

example : extWindow ([0, 1, 2] : List (Fin 4)) .back 3 = [0, 1, 2, 3] := by decide

example : extEdge dnaComplement [0, 3, 2] .back 3 = edgeACAT := by decide

example : extEdge dnaComplement [0, 1, 0] .back 3 = edgeACAT := by decide

example : extEdge dnaComplement [0, 3, 2] .front 1 = loopATG := by decide

example : nbr dnaComplement [0, 3, 2] .back 3 = ([0, 1, 0], .back) := by decide

example : nbr dnaComplement [0, 3, 2] .front 1 = ([0, 3, 2], .front) := by decide

example : nbr dnaComplement [1, 2, 0] .back 1 = ([2, 0, 1], .front) := by decide

-- `CGA` at position `0` is canonical and starts the sequence.
example : occurrenceInput dnaComplement 3 [1, 2, 0, 1, 0, 3, 2, 3, 1, 3, 3, 0, 2] 0 =
    (none, some 1) := by
  decide

-- `CAT` at position `3` is `ATG` reverse-complemented: complements of `G` and of `A`.
example : occurrenceInput dnaComplement 3 [1, 2, 0, 1, 0, 3, 2, 3, 1, 3, 3, 0, 2] 3 =
    (some 1, some 3) := by
  decide

-- `GTC` at position `6` is `GAC` reverse-complemented: complements of `T` and of `T`.
example : occurrenceInput dnaComplement 3 [1, 2, 0, 1, 0, 3, 2, 3, 1, 3, 3, 0, 2] 6 =
    (some 0, some 0) := by
  decide

-- `TCT` at position `7` is `AGA` reverse-complemented: complements of `T` and of `G`.
example : occurrenceInput dnaComplement 3 [1, 2, 0, 1, 0, 3, 2, 3, 1, 3, 3, 0, 2] 7 =
    (some 0, some 1) := by
  decide

-- `TAG` at position `10` is `CTA` reverse-complemented and ends the sequence.
example : occurrenceInput dnaComplement 3 [1, 2, 0, 1, 0, 3, 2, 3, 1, 3, 3, 0, 2] 10 =
    (none, some 0) := by
  decide

example : (passRecords dnaComplement 3 fig1).length = 17 := by decide

example : (passRecords dnaComplement 3 fig1).head? = some ([1, 2, 0], (none, some 1)) := by
  decide

example : passInputs dnaComplement 3 fig1 [0, 3, 2] = [(some 1, some 3), (some 1, some 3)] := by
  decide

example : passInputs dnaComplement 3 fig1 [2, 0, 1] = [(some 1, some 0), (some 0, some 0)] := by
  decide

example : passInputs dnaComplement 3 fig1 [0, 0, 0] = [] := by decide

example : tableStep (fun _ => .unvisited) (([0, 1, 0] : List (Fin 4)), (some 2, some 3))
    [0, 1, 0] = .visited (.single 2) (.single 3) := by
  decide

example : tableStep (fun _ => .unvisited) (([0, 1, 0] : List (Fin 4)), (some 2, some 3))
    [0, 3, 2] = .unvisited := by
  decide

example : tableStep (fun _ => .visited (.single 1) (.single 3))
    (([0, 1, 0] : List (Fin 4)), (some 2, some 3)) [0, 1, 0] = .visited .multi (.single 3) := by
  decide

example : stateTable dnaComplement 3 fig1 [0, 3, 2] = .visited (.single 1) (.single 3) := by
  decide

example : stateTable dnaComplement 3 fig1 [0, 2, 1] = .visited (.single 2) .multi := by
  decide

example : stateTable dnaComplement 3 fig1 [2, 0, 1] = .visited .multi (.single 0) := by
  decide

example : stateTable dnaComplement 3 fig1 [0, 0, 0] = .unvisited := by decide

-- The last record of the pass is the only occurrence of `AAC`.
example : stateTable dnaComplement 3 [[0, 0, 0, 1]] [0, 0, 1] = .visited (.single 0) .multi := by
  decide

/-! ### Final states of the ten vertices of Figure 1 -/

example : finalState dnaComplement 3 fig1 [0, 0, 2] = .visited (.single 3) (.single 0) := by decide

example : finalState dnaComplement 3 fig1 [0, 1, 0] = .visited (.single 2) (.single 3) := by decide

example : finalState dnaComplement 3 fig1 [0, 2, 0] = .visited (.single 0) .multi := by decide

example : finalState dnaComplement 3 fig1 [0, 2, 1] = .visited (.single 2) .multi := by decide

example : finalState dnaComplement 3 fig1 [0, 3, 2] = .visited (.single 1) (.single 3) := by decide

example : finalState dnaComplement 3 fig1 [1, 2, 0] = .visited .multi (.single 1) := by decide

example : finalState dnaComplement 3 fig1 [1, 3, 0] = .visited .multi (.single 0) := by decide

example : finalState dnaComplement 3 fig1 [1, 3, 1] = .visited (.single 2) (.single 3) := by decide

example : finalState dnaComplement 3 fig1 [2, 0, 1] = .visited .multi (.single 0) := by decide

example : finalState dnaComplement 3 fig1 [3, 0, 0] = .visited (.single 1) (.single 2) := by decide

example : finalState dnaComplement 3 fig1 [0, 0, 0] = .unvisited := by decide

-- Odd-order bound: at most four edges at a side, here two at the front of `GAC`.
example : (sideEdges dnaComplement 3 fig1 [2, 0, 1] .front).card ≤ 4 :=
  card_sideEdges_le_four (n := 1) (by
    simp only [vertices, Finset.mem_sort]
    decide) .front

end CSLibExtTest.Bioinformatics.Assembly.FlankingVertexAutomaton
