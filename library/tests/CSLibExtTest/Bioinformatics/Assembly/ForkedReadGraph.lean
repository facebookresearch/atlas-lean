/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Bioinformatics.Assembly.ForkedReadGraph
public import Mathlib.Algebra.Order.Field.Rat
public import Mathlib.Data.Fin.VecNotation
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith

/-!
# Tests for the forked read graph and unsplittable flow covering

Reads are words over `Fin 2`. The main example has three overlapping amplicons on the genome
positions `0–2`, `1–3` and `2–4`, so both overlaps have length `2`. The first amplicon holds the
reads `110` (twice), `010`, `101` and `000`; the second `100`, `101` and `011`; the third `001`,
`010`, `111` and `100`. Between the first two amplicons the overlap word `10` gives a `2 × 2`
clique and `01` a `1 × 1` clique, and `000` has no consistent read; between the last two the
words `00`, `01` and `11` give three `1 × 1` cliques, and `100` has no consistent read. The read
graph has `13` vertices, `16` arcs and `5` source–sink paths; the forked graph has `18` vertices
and `20` arcs. A variant `11001` gives the path through `110`, `100` and `001`.

The covering program is checked on the forked graph of this example (three path flows of values
`2 / 5`, `1 / 3` and `1 / 3`, a solution that misses a demand and one that splits a commodity)
and on the diamond digraph `0 → 1 → 3`, `0 → 2 → 3` (feasibility, each failing constraint, the
objective, optimality and the estimated frequencies).
-/

@[expose] public section

namespace CSLibExtTest.Bioinformatics.Assembly.ForkedReadGraph

open Cslib.Bioinformatics.Assembly.ForkedReadGraph

/-- The three overlapping amplicons of the main example (and the third again for `n ≥ 2`). -/
def A : ℕ → Amplicon (Fin 2)
  | 0 => ⟨{[1, 1, 0], [1, 1, 0], [0, 1, 0], [1, 0, 1], [0, 0, 0]}, 0, 2, by decide, by decide⟩
  | 1 => ⟨{[1, 0, 0], [1, 0, 1], [0, 1, 1]}, 1, 3, by decide, by decide⟩
  | _ => ⟨{[0, 0, 1], [0, 1, 0], [1, 1, 1], [1, 0, 0]}, 2, 4, by decide, by decide⟩

/-- The read-graph vertex of the read `r` of the amplicon `A i`. -/
abbrev v (i : Fin 3) (r : List (Fin 2)) (h : r ∈ (A i).reads := by decide) : ReadVertex A 3 :=
  .read i r h

/-- The forked-graph vertex of a read. -/
abbrev b (i : Fin 3) (r : List (Fin 2)) (h : r ∈ (A i).reads := by decide) :
    ForkedVertex A 3 :=
  .base (.read i r h)

/-- The fork vertex of the overlap word `w` at stage `i`. -/
abbrev fk (i : Fin 3) (w : List (Fin 2)) (h : w ∈ blockKeys A 3 i := by decide) :
    ForkedVertex A 3 :=
  .fork i w h

/-! ### Amplicons -/

-- Every amplicon has `start < stop`, so none has equal first and last positions.
example : ¬ ∃ B : Amplicon (Fin 2), B.start = B.stop :=
  fun ⟨B, h⟩ => absurd B.start_lt_stop (by omega)

-- Every read of an amplicon has length `stop - start + 1`.
example : ¬ ∃ B : Amplicon (Fin 2), ∃ r ∈ B.reads, r.length ≠ B.stop - B.start + 1 :=
  fun ⟨B, r, hr, hne⟩ => hne (B.length_eq r hr)

example : (A 0).start = 0 ∧ (A 0).stop = 2 ∧ (A 2).start = 2 ∧ (A 2).stop = 4 := by decide

/-- Two amplicons with the same positions; the overlap of `C 0` and `C 1` has length `3`. -/
def C : ℕ → Amplicon (Fin 2)
  | 0 => ⟨{[0, 1, 1]}, 2, 4, by decide, by decide⟩
  | _ => ⟨{[0, 1, 1], [1, 1, 0]}, 2, 4, by decide, by decide⟩

/-- Amplicons whose second one starts before the first. -/
def Bstart : ℕ → Amplicon (Fin 2)
  | 0 => ⟨{[0, 1]}, 1, 2, by decide, by decide⟩
  | _ => ⟨{[0, 1, 1]}, 0, 2, by decide, by decide⟩

/-- Amplicons where the second one starts at the last position of the first. -/
def Btouch : ℕ → Amplicon (Fin 2)
  | 0 => ⟨{[0, 1]}, 0, 1, by decide, by decide⟩
  | _ => ⟨{[1, 0]}, 1, 2, by decide, by decide⟩

/-- Amplicons where the second one ends before the first. -/
def Bstop : ℕ → Amplicon (Fin 2)
  | 0 => ⟨{[0, 1, 1, 0]}, 0, 3, by decide, by decide⟩
  | _ => ⟨{[1, 1]}, 1, 2, by decide, by decide⟩

/-- Two overlapping amplicons followed by one that starts too early, at index `2`. -/
def Bend : ℕ → Amplicon (Fin 2)
  | 0 => ⟨{[0, 1, 1]}, 0, 2, by decide, by decide⟩
  | 1 => ⟨{[1, 1, 0]}, 1, 3, by decide, by decide⟩
  | _ => ⟨{[0, 1]}, 0, 1, by decide, by decide⟩

example : IsOverlapping A 3 := fun i hi => by
  have : i < 2 := by omega
  interval_cases i <;> decide

-- Equal first positions and equal last positions are allowed.
example : IsOverlapping C 2 := fun i hi => by
  have : i < 1 := by omega
  interval_cases i; decide

-- Only the indices `i` with `i + 1 < m` are constrained.
example : IsOverlapping Bend 2 := fun i hi => by
  have : i < 1 := by omega
  interval_cases i; decide

example : ¬ IsOverlapping Bend 3 := fun h => absurd (h 1 (by decide)) (by decide)

example : ¬ IsOverlapping Bstart 2 := fun h => absurd (h 0 (by decide)) (by decide)

example : ¬ IsOverlapping Btouch 2 := fun h => absurd (h 0 (by decide)) (by decide)

example : ¬ IsOverlapping Bstop 2 := fun h => absurd (h 0 (by decide)) (by decide)

example : overlapLength A 0 = 2 ∧ overlapLength A 1 = 2 ∧ overlapLength C 0 = 3 := by decide

example : overlapLength Bstop 0 = 3 ∧ overlapLength Bstart 0 = 3 := by decide

/-! ### Consistency and the read graph -/

example : Precedes A 0 [1, 1, 0] [1, 0, 0] := by decide

example : Precedes A 0 [0, 1, 0] [1, 0, 1] := by decide

example : Precedes A 1 [1, 0, 1] [0, 1, 0] := by decide

-- The suffix `10` of `110` is not the prefix `01` of `011`.
example : ¬ Precedes A 0 [1, 1, 0] [0, 1, 1] := by decide

-- The suffix is compared, not the prefix: `101` starts with `10` but ends with `01`.
example : ¬ Precedes A 0 [1, 0, 1] [1, 0, 0] := by decide

-- `1110` ends with `10` but is no read of `A 0`; `10` starts with `10` but is no read of `A 1`.
example : ¬ Precedes A 0 [1, 1, 1, 0] [1, 0, 0] := by decide

example : ¬ Precedes A 0 [1, 1, 0] [1, 0] := by decide

-- The amplicons are compared at stage `i`: `110` is no read of `A 1`.
example : ¬ Precedes A 1 [1, 1, 0] [1, 0, 0] := by decide

example : Precedes C 0 [0, 1, 1] [0, 1, 1] ∧ ¬ Precedes C 0 [0, 1, 1] [1, 1, 0] := by decide

example : Fintype.card (ReadVertex A 3) = 13 := by decide

example : Fintype.card (ReadVertex A 1) = 6 := by decide

example : (v 1 [1, 0, 0]).amplicon = some 1 ∧ (ReadVertex.source : ReadVertex A 3).amplicon = none ∧
    (ReadVertex.sink : ReadVertex A 3).amplicon = none := by
  decide

example : (readGraph A 3).Adj .source (v 0 [1, 1, 0]) := by decide

example : ¬ (readGraph A 3).Adj .source (v 1 [1, 0, 0]) := by decide

example : (readGraph A 3).Adj (v 2 [1, 0, 0]) .sink := by decide

example : ¬ (readGraph A 3).Adj (v 1 [1, 0, 0]) .sink := by decide

example : (readGraph A 3).Adj (v 0 [1, 1, 0]) (v 1 [1, 0, 1]) := by decide

example : ¬ (readGraph A 3).Adj (v 0 [1, 1, 0]) (v 1 [0, 1, 1]) := by decide

-- No arc goes backwards, skips a stage, or joins two reads of one amplicon.
example : ¬ (readGraph A 3).Adj (v 1 [1, 0, 1]) (v 0 [1, 1, 0]) := by decide

example : ¬ (readGraph A 3).Adj (v 0 [1, 1, 0]) (v 2 [1, 0, 0]) := by decide

example : ¬ (readGraph A 3).Adj (v 1 [1, 0, 1]) (v 1 [1, 0, 1]) := by decide

example : ¬ (readGraph A 3).Adj .source .sink ∧ ¬ (readGraph A 3).Adj .sink .source ∧
    ¬ (readGraph A 3).Adj (v 0 [1, 1, 0]) .source ∧
    ¬ (readGraph A 3).Adj .sink (v 2 [1, 0, 0]) := by
  decide

example : (Finset.univ.filter fun p : ReadVertex A 3 × ReadVertex A 3 =>
    (readGraph A 3).Adj p.1 p.2).card = 16 := by
  decide

-- With one amplicon its reads join the source to the sink directly.
example : (readGraph A 1).Adj .source (.read 0 [0, 0, 0] (by decide)) ∧
    (readGraph A 1).Adj (.read 0 [0, 0, 0] (by decide)) .sink := by
  decide

example : (v 0 [1, 1, 0]).stage = 1 ∧ (v 2 [1, 0, 0]).stage = 3 ∧
    (ReadVertex.source : ReadVertex A 3).stage = 0 ∧
    (ReadVertex.sink : ReadVertex A 3).stage = 4 := by
  decide

/-! ### Read frequencies -/

example : (readFrequency (A 0) [1, 1, 0] : ℚ) = 2 / 5 := by decide +kernel

example : (readFrequency (A 0) [0, 0, 0] : ℚ) = 1 / 5 := by decide +kernel

example : (readFrequency (A 1) [1, 0, 0] : ℚ) = 1 / 3 := by decide +kernel

example : (readFrequency (A 0) [1, 1, 1] : ℚ) = 0 := by decide +kernel

/-- An amplicon with no reads. -/
def E : Amplicon (Fin 2) := ⟨0, 0, 1, by decide, by decide⟩

example : (readFrequency E [0, 1] : ℚ) = 0 := by decide +kernel

example : ((v 0 [1, 1, 0]).weight : ℚ) = 2 / 5 ∧
    ((ReadVertex.source : ReadVertex A 3).weight : ℚ) = 0 ∧
    ((ReadVertex.sink : ReadVertex A 3).weight : ℚ) = 0 := by
  decide +kernel

example : ∑ r ∈ (A 0).reads.toFinset, (readFrequency (A 0) r : ℚ) = 1 := by decide +kernel

/-! ### Variants -/

example : window [1, 1, 0, 0, 1] (A 0) = [1, 1, 0] ∧ window [1, 1, 0, 0, 1] (A 1) = [1, 0, 0] ∧
    window [1, 1, 0, 0, 1] (A 2) = [0, 0, 1] := by
  decide

example : window [1, 1, 0] (A 1) = [1, 0] := by decide

/-- The windows of the variant `11001` are reads. -/
theorem hv : ∀ i : Fin 3, window [1, 1, 0, 0, 1] (A i) ∈ (A i).reads := by decide

example : variantPath A 3 [1, 1, 0, 0, 1] hv =
    [.source, v 0 [1, 1, 0], v 1 [1, 0, 0], v 2 [0, 0, 1], .sink] := by
  decide

example : (readGraph A 3).IsPathBetween .source .sink (variantPath A 3 [1, 1, 0, 0, 1] hv) := by
  unfold Digraph.IsPathBetween Digraph.IsWalkBetween; decide

-- The variant `11011` has the window `011` at `A 2`, which is no read of `A 2`.
example : window [1, 1, 0, 1, 1] (A 2) ∉ (A 2).reads := by decide

/-! ### Cliques -/

example : blockKeys A 3 0 = {[1, 0], [0, 1]} := by decide

example : blockKeys A 3 1 = {[0, 0], [0, 1], [1, 1]} := by decide

example : blockKeys A 3 2 = ∅ ∧ blockKeys A 2 1 = ∅ := by decide

example : block A 3 0 [1, 0] = {v 0 [1, 1, 0], v 0 [0, 1, 0], v 1 [1, 0, 0], v 1 [1, 0, 1]} := by
  decide

example : block A 3 0 [0, 1] = {v 0 [1, 0, 1], v 1 [0, 1, 1]} := by decide

example : block A 3 1 [0, 1] = {v 1 [1, 0, 1], v 2 [0, 1, 0]} := by decide

-- A read shorter than the overlap has no suffix or prefix of that length.
example : block Bstart 2 0 [0, 1] = ∅ ∧ block Bstop 2 0 [1, 1] = ∅ ∧
    block Bstop 2 0 [1, 1, 0] = {.read 0 [0, 1, 1, 0] (by decide)} := by
  decide

-- A word without consistent reads gives the reads with that suffix or prefix only.
example : block A 3 0 [0, 0] = {v 0 [0, 0, 0]} := by decide

example : (blocks A 3 0).card = 2 ∧ (blocks A 3 1).card = 3 ∧ blocks A 3 2 = ∅ := by decide

example : IsBipartiteClique A 3 0 (block A 3 0 [1, 0]) := by
  decide +kernel

-- A vertex outside the two amplicons, or a missing arc, breaks a clique.
example : ¬ IsBipartiteClique A 3 0 {v 0 [1, 1, 0], v 2 [1, 0, 0]} := by
  decide +kernel

example : ¬ IsBipartiteClique A 3 0 {v 0 [1, 1, 0], v 1 [0, 1, 1]} := by
  decide +kernel

example : ¬ IsBipartiteClique A 3 0 {.source, v 0 [1, 1, 0]} := by
  decide +kernel

-- A set within one amplicon is a clique.
example : IsBipartiteClique A 3 0 {v 0 [1, 1, 0], v 0 [0, 0, 0]} := by
  decide +kernel

set_option maxRecDepth 8000 in
example : IsBicliquePartition A 3 0 (blocks A 3 0) := by
  decide +kernel

set_option maxRecDepth 8000 in
example : IsBicliquePartition A 3 1 (blocks A 3 1) := by
  decide +kernel

-- Each part needs a vertex in both amplicons.
set_option maxRecDepth 8000 in
example : ¬ IsBicliquePartition A 3 0 (insert {v 0 [0, 0, 0]} (blocks A 3 0)) := by
  decide +kernel

set_option maxRecDepth 8000 in
example : ¬ IsBicliquePartition A 3 1 (insert {v 2 [1, 0, 0]} (blocks A 3 1)) := by
  decide +kernel

-- The parts must be disjoint and must cover every arc between the amplicons.
set_option maxRecDepth 8000 in
example : ¬ IsBicliquePartition A 3 0
    (insert {v 0 [1, 1, 0], v 1 [1, 0, 0]} (blocks A 3 0)) := by
  decide +kernel

set_option maxRecDepth 8000 in
example : ¬ IsBicliquePartition A 3 0 {block A 3 0 [1, 0]} := by
  decide +kernel

-- A part with a vertex outside the two amplicons fails.
set_option maxRecDepth 8000 in
example :
    ¬ IsBicliquePartition A 3 0 {block A 3 0 [1, 0], insert .source (block A 3 0 [0, 1])} := by
  decide +kernel

-- A part that is not complete fails.
set_option maxRecDepth 8000 in
example : ¬ IsBicliquePartition A 3 0 {block A 3 0 [1, 0] ∪ block A 3 0 [0, 1]} := by
  decide +kernel

-- Arcs are compared at the given stage only.
set_option maxRecDepth 8000 in
example : ¬ IsBicliquePartition A 3 1 (blocks A 3 0) := by
  decide +kernel

/-! ### The forked read graph -/

example : Fintype.card (ForkedVertex A 3) = 18 := by decide

example : (forkedGraph A 3).Adj (.base .source) (b 0 [1, 1, 0]) := by decide

example : (forkedGraph A 3).Adj (b 2 [1, 0, 0]) (.base .sink) := by decide

-- The arcs between reads are deleted.
example : ¬ (forkedGraph A 3).Adj (b 0 [1, 1, 0]) (b 1 [1, 0, 0]) := by decide

example : (forkedGraph A 3).Adj (b 0 [1, 1, 0]) (fk 0 [1, 0]) ∧
    (forkedGraph A 3).Adj (b 0 [0, 1, 0]) (fk 0 [1, 0]) := by
  decide

example : (forkedGraph A 3).Adj (fk 0 [1, 0]) (b 1 [1, 0, 0]) ∧
    (forkedGraph A 3).Adj (fk 0 [1, 0]) (b 1 [1, 0, 1]) := by
  decide

-- `101` is in the clique of `10` as a read of `A 1` only.
example : ¬ (forkedGraph A 3).Adj (b 0 [1, 0, 1]) (fk 0 [1, 0]) ∧
    (forkedGraph A 3).Adj (b 0 [1, 0, 1]) (fk 0 [0, 1]) := by
  decide

example : ¬ (forkedGraph A 3).Adj (fk 0 [1, 0]) (b 0 [1, 1, 0]) ∧
    ¬ (forkedGraph A 3).Adj (b 1 [1, 0, 0]) (fk 0 [1, 0]) ∧
    ¬ (forkedGraph A 3).Adj (fk 0 [1, 0]) (b 2 [1, 0, 0]) := by
  decide

example : ¬ (forkedGraph A 3).Adj (fk 0 [1, 0]) (fk 1 [0, 0]) ∧
    ¬ (forkedGraph A 3).Adj (.base .source) (fk 0 [1, 0]) ∧
    ¬ (forkedGraph A 3).Adj (fk 1 [0, 0]) (.base .sink) ∧
    ¬ (forkedGraph A 3).Adj (.base .source) (.base .sink) := by
  decide

example : (Finset.univ.filter fun p : ForkedVertex A 3 × ForkedVertex A 3 =>
    (forkedGraph A 3).Adj p.1 p.2).card = 20 := by
  decide

-- The clique of `10` has `2 * 2` arcs; its fork has `2` incoming and `2` outgoing arcs.
example : ((block A 3 0 [1, 0] ×ˢ block A 3 0 [1, 0]).filter
    fun e => (readGraph A 3).Adj e.1 e.2).card = 4 := by
  decide

example : (Finset.univ.filter fun x => (forkedGraph A 3).Adj x (fk 0 [1, 0])).card = 2 ∧
    (Finset.univ.filter fun y => (forkedGraph A 3).Adj (fk 0 [1, 0]) y).card = 2 := by
  decide

example : ((block A 3 0 [1, 0]).filter fun x => x.amplicon = some 0).card = 2 := by decide

example : (ForkedVertex.base .source : ForkedVertex A 3).stage = 0 ∧ (b 0 [1, 1, 0]).stage = 1 ∧
    (fk 0 [1, 0]).stage = 2 ∧ (b 1 [1, 0, 0]).stage = 3 ∧ (fk 1 [0, 0]).stage = 4 ∧
    (b 2 [0, 0, 1]).stage = 5 ∧ (ForkedVertex.base .sink : ForkedVertex A 3).stage = 6 := by
  decide

example : (fk 0 [1, 0]).toBase? = none ∧ (b 0 [1, 1, 0]).toBase? = some (v 0 [1, 1, 0]) := by
  decide

/-- The forked path of the variant `11001`. -/
def P₁ : List (ForkedVertex A 3) :=
  [.base .source, b 0 [1, 1, 0], fk 0 [1, 0], b 1 [1, 0, 0], fk 1 [0, 0], b 2 [0, 0, 1],
    .base .sink]

/-- The forked path through `010`, `101` and `010`. -/
def P₂ : List (ForkedVertex A 3) :=
  [.base .source, b 0 [0, 1, 0], fk 0 [1, 0], b 1 [1, 0, 1], fk 1 [0, 1], b 2 [0, 1, 0],
    .base .sink]

/-- The forked path through `101`, `011` and `111`. -/
def P₃ : List (ForkedVertex A 3) :=
  [.base .source, b 0 [1, 0, 1], fk 0 [0, 1], b 1 [0, 1, 1], fk 1 [1, 1], b 2 [1, 1, 1],
    .base .sink]

example : (forkedGraph A 3).IsPathBetween (.base .source) (.base .sink) P₁ ∧
    (forkedGraph A 3).IsPathBetween (.base .source) (.base .sink) P₂ ∧
    (forkedGraph A 3).IsPathBetween (.base .source) (.base .sink) P₃ := by
  unfold Digraph.IsPathBetween Digraph.IsWalkBetween; decide

example : eraseForks P₁ = variantPath A 3 [1, 1, 0, 0, 1] hv := by decide

example : eraseForks [b 0 [1, 1, 0], fk 0 [1, 0], fk 1 [0, 0], .base .sink] =
    [v 0 [1, 1, 0], .sink] := by
  decide

-- Deleting the forks keeps repeated vertices.
example : eraseForks [b 0 [1, 1, 0], fk 0 [1, 0], b 0 [1, 1, 0]] =
    [v 0 [1, 1, 0], v 0 [1, 1, 0]] := by
  decide

-- A list that skips a fork is no path of the forked graph.
example : ¬ (forkedGraph A 3).IsPathBetween (.base .source) (.base .sink)
    [.base .source, b 0 [1, 1, 0], b 1 [1, 0, 0], fk 1 [0, 0], b 2 [0, 0, 1], .base .sink] := by
  unfold Digraph.IsPathBetween Digraph.IsWalkBetween; decide

example : (forkedDemand A 3 (b 0 [1, 1, 0]) (fk 0 [1, 0]) : ℚ) = 2 / 5 ∧
    (forkedDemand A 3 (fk 0 [1, 0]) (b 1 [1, 0, 1]) : ℚ) = 1 / 3 ∧
    (forkedDemand A 3 (.base .source) (b 0 [1, 1, 0]) : ℚ) = 0 ∧
    (forkedDemand A 3 (b 2 [1, 0, 0]) (.base .sink) : ℚ) = 0 ∧
    (forkedDemand A 3 (b 0 [1, 1, 0]) (b 1 [1, 0, 0]) : ℚ) = 0 := by
  decide +kernel

/-! ### The covering program on the diamond digraph -/

/-- The diamond digraph with arcs `0 → 1`, `0 → 2`, `1 → 3` and `2 → 3`. -/
def D : Digraph (Fin 4) where
  Adj u w := (u = 0 ∧ (w = 1 ∨ w = 2)) ∨ (w = 3 ∧ (u = 1 ∨ u = 2))

instance : DecidableRel D.Adj := fun u w => by unfold D; infer_instance

/-- Demands `1 / 2` on `0 → 1` and `1 / 4` on `2 → 3`. -/
def dD (u w : Fin 4) : ℚ := if u = 0 ∧ w = 1 then 1 / 2 else if u = 2 ∧ w = 3 then 1 / 4 else 0

/-- Two path flows: `1 / 2` along `0 1 3` and `1 / 4` along `0 2 3`. -/
def gD : Fin 2 → Arc D → ℚ := ![pathFlow D [0, 1, 3] (1 / 2), pathFlow D [0, 2, 3] (1 / 4)]

/-- The indicators of the two paths. -/
def fD : Fin 2 → Arc D → ℚ := ![pathFlow D [0, 1, 3] 1, pathFlow D [0, 2, 3] 1]

example : pathFlow D [0, 1, 3] (1 / 2 : ℚ) ⟨(0, 1), by decide⟩ = 1 / 2 ∧
    pathFlow D [0, 1, 3] (1 / 2 : ℚ) ⟨(1, 3), by decide⟩ = 1 / 2 ∧
    pathFlow D [0, 1, 3] (1 / 2 : ℚ) ⟨(0, 2), by decide⟩ = 0 ∧
    pathFlow D [3, 1, 0] (1 / 2 : ℚ) ⟨(0, 1), by decide⟩ = 0 := by
  decide +kernel

example : inflow D (gD 0) 3 = 1 / 2 ∧ outflow D (gD 0) 3 = 0 ∧ inflow D (gD 0) 0 = 0 ∧
    outflow D (gD 0) 0 = 1 / 2 ∧ inflow D (gD 1) 2 = 1 / 4 ∧ outflow D (gD 1) 1 = 0 := by
  decide +kernel

example : IsCovering D 0 3 dD 2 gD fD := by decide +kernel

example : coverCost D 0 gD = 3 / 4 := by decide +kernel

example : variantFrequency D 0 gD 0 = 2 / 3 ∧ variantFrequency D 0 gD 1 = 1 / 3 := by
  decide +kernel

-- A demand above the flow it gets.
example : ¬ IsCovering D 0 3 (fun u w => if u = 1 ∧ w = 3 then (3 / 4 : ℚ) else dD u w) 2 gD
    fD := by
  decide +kernel

-- A flow that is not conserved at `1`.
example : ¬ IsCovering D 0 3 dD 2 ![pathFlow D [0, 1] (1 / 2), gD 1] fD := by decide +kernel

-- A commodity split at `0`: its indicators leave `0` twice.
example : ¬ IsCovering D 0 3 dD 1 ![fun e => gD 0 e + gD 1 e] ![fun e => fD 0 e + fD 1 e] := by
  decide +kernel

-- Indicators that leave `0` twice although the flow uses one path.
example : ¬ IsCovering D 0 3 (fun _ _ => 0) 1 ![pathFlow D [0, 1, 3] (1 / 2 : ℚ)]
    ![fun e => pathFlow D [0, 1, 3] 1 e + if e.1 = (0, 2) then 1 else 0] := by
  decide +kernel

-- A flow above its indicator.
example : ¬ IsCovering D 0 3 dD 2 gD ![pathFlow D [0, 1, 3] 1, pathFlow D [0, 1, 3] 1] := by
  decide +kernel

-- Indicators that are not `0` or `1`.
example : ¬ IsCovering D 0 3 dD 2 gD ![pathFlow D [0, 1, 3] (1 / 2), pathFlow D [0, 2, 3] 1] := by
  decide +kernel

-- A negative flow.
example : ¬ IsCovering D 0 3 (fun _ _ => (-1 : ℚ)) 1 ![fun _ => -1] ![fun _ => 0] := by
  decide +kernel

-- Conservation is not asked at the source and the sink.
example : IsCovering D 0 3 (fun _ _ => 0) 1 ![pathFlow D [0, 1, 3] (1 / 2 : ℚ)]
    ![pathFlow D [0, 1, 3] 1] := by
  decide +kernel

-- The empty commodity family covers only zero demands.
example : IsCovering D 0 3 (fun _ _ => (0 : ℚ)) 0 ![] ![] := by decide +kernel

example : coverCost D 3 gD = 0 := by decide +kernel

/-- A costlier feasible solution: `1 / 2` along both paths. -/
def gD' : Fin 2 → Arc D → ℚ := ![pathFlow D [0, 1, 3] (1 / 2), pathFlow D [0, 2, 3] (1 / 2)]

example : IsCovering D 0 3 dD 2 gD' fD ∧ coverCost D 0 gD' = 1 := by decide +kernel

example : ¬ IsOptimalCovering D 0 3 dD 2 gD' fD :=
  fun h => absurd (h.2 gD fD (by decide +kernel)) (by decide +kernel)

-- The zero solution costs less but is not feasible.
example : ¬ IsOptimalCovering D 0 3 dD 2 0 0 := fun h => absurd h.1 (by decide +kernel)

example : IsOptimalCovering D 0 3 dD 2 gD fD := by
  refine ⟨by decide +kernel, fun g' f' h' => ?_⟩
  have h₁ := h'.1 ⟨(0, 1), by decide⟩
  have h₂ := h'.1 ⟨(2, 3), by decide⟩
  have c₁ := h'.2.1 0 2 (by decide) (by decide)
  have c₂ := h'.2.1 1 2 (by decide) (by decide)
  have e : coverCost D 0 gD = 3 / 4 := by decide +kernel
  rw [e]
  simp only [coverCost, outflow, inflow, Fin.sum_univ_two, Fin.sum_univ_four, dD] at h₁ h₂ c₁ c₂ ⊢
  simp [D] at h₁ h₂ c₁ c₂ ⊢
  linarith

/-! ### The covering program on the forked read graph -/

/-- Path flows of values `2 / 5`, `1 / 3` and `1 / 3` along the three forked paths. -/
def gH : Fin 3 → Arc (forkedGraph A 3) → ℚ :=
  ![pathFlow _ P₁ (2 / 5), pathFlow _ P₂ (1 / 3), pathFlow _ P₃ (1 / 3)]

/-- The indicators of the three forked paths. -/
def fH : Fin 3 → Arc (forkedGraph A 3) → ℚ :=
  ![pathFlow _ P₁ 1, pathFlow _ P₂ 1, pathFlow _ P₃ 1]

example :
    IsCovering (forkedGraph A 3) (.base .source) (.base .sink) (forkedDemand A 3) 3 gH fH := by
  decide +kernel

example : coverCost (forkedGraph A 3) (.base .source) gH = 16 / 15 := by decide +kernel

-- With `1 / 3` along the first path, the arc from `110` (frequency `2 / 5`) is not covered.
example : ¬ IsCovering (forkedGraph A 3) (.base .source) (.base .sink) (forkedDemand A 3) 3
    ![pathFlow _ P₁ (1 / 3), pathFlow _ P₂ (1 / 3), pathFlow _ P₃ (1 / 3)] fH := by
  decide +kernel

-- One commodity along both paths through the fork of `10` leaves the source twice.
example : ¬ IsCovering (forkedGraph A 3) (.base .source) (.base .sink) (forkedDemand A 3) 2
    ![fun e => pathFlow _ P₁ (2 / 5 : ℚ) e + pathFlow _ P₂ (1 / 3) e, pathFlow _ P₃ (1 / 3)]
    ![fun e => pathFlow _ P₁ (1 : ℚ) e + pathFlow _ P₂ 1 e, pathFlow _ P₃ 1] := by
  decide +kernel

end CSLibExtTest.Bioinformatics.Assembly.ForkedReadGraph
