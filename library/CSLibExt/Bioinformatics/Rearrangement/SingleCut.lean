/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.DCJMedianDefs
public import Mathlib.Combinatorics.SimpleGraph.Metric
public import Mathlib.Data.Set.Card

/-!
# Counting single-cut genome rearrangements

The vertices of `scoj` and `scaj` are genomes, not gene extremities. Their edges are single
operations. The input to both counting problems uses one common gene set and a list of genomes.

Source: ATLAS, *Counting complexity of single-cut genome rearrangement scenarios and medians*,
Genomes and operations. The page credits Bailey et al. (2023), §2,
Definitions 2.1–2.4 (not read; unverified). The bitstring format is a convention here.
-/

@[expose] public section

namespace Cslib.Bioinformatics.Rearrangement.SingleCut

open MetaMathlibExt.Complexity.NPComplete.DCJMedian (IsGenome)
open MetaMathlibExt.BitstringEncoding (bitDecode bitEncode)

/-- A genome on `n` distinct directed genes in the adjacency representation. Gene `i` has tail
`2i` and head `2i + 1`. A vertex of the genome is either a matched pair of extremities (an
adjacency) or an unmatched extremity (a telomere). Both linear and circular chromosomes are
allowed. -/
abbrev Genome (n : ℕ) := {G : SimpleGraph (Fin (2 * n)) // IsGenome G}

/-- The Single Cut or Join graph: a cut removes one adjacency, and a join is a cut in reverse. -/
def scoj (n : ℕ) : SimpleGraph (Genome n) :=
  SimpleGraph.fromRel fun G H => ∃ a b, G.val.Adj a b ∧ H.val = G.val.deleteEdges {s(a, b)}

/-- The Single Cut-and-Join graph allows cuts and joins, and also the exchange of the partner
`b` of `a` with a telomere `c`: adjacency `ab` becomes `ac` and `b` becomes a telomere. -/
def scaj (n : ℕ) : SimpleGraph (Genome n) :=
  scoj n ⊔ SimpleGraph.fromRel fun G H =>
    ∃ a b c, G.val.Adj a b ∧ (∀ x, ¬ G.val.Adj c x) ∧
      H.val = G.val.deleteEdges {s(a, b)} ⊔ SimpleGraph.edge a c

/-- Every two genomes on the same genes are connected by cuts and joins. -/
theorem scoj_connected (n : ℕ) : (scoj n).Connected := by
  let E : Genome n := ⟨⊥, fun _ _ _ h => h.elim⟩
  refine (SimpleGraph.connected_iff_exists_forall_reachable _).2 ⟨E, fun G => ?_⟩
  induction G using WellFoundedLT.induction with
  | ind G ih =>
    by_cases h : G.val = ⊥
    · rw [show G = E from Subtype.ext h]
    obtain ⟨a, b, hab⟩ := SimpleGraph.ne_bot_iff_exists_adj.mp h
    let H : Genome n := ⟨G.val.deleteEdges {s(a, b)}, fun v x y hx hy =>
      G.property v x y (SimpleGraph.deleteEdges_adj.mp hx).1 (SimpleGraph.deleteEdges_adj.mp hy).1⟩
    have hlt : H < G := by
      refine lt_of_le_not_ge (SimpleGraph.deleteEdges_le _) (fun hle => ?_)
      exact (SimpleGraph.deleteEdges_adj.mp (hle hab)).2 (Set.mem_singleton _)
    have hstep : (scoj n).Adj G H := ⟨hlt.ne', Or.inl ⟨a, b, hab, rfl⟩⟩
    exact (ih H hlt).trans hstep.symm.reachable

/-- Every two genomes on the same genes are connected in the Single Cut-and-Join graph. -/
theorem scaj_connected (n : ℕ) : (scaj n).Connected :=
  (scoj_connected n).mono le_sup_left

variable {n : ℕ}

/-- Number of shortest SCaJ scenarios from `G` to `H`. A scenario records the successive
states, including both endpoints; choices of notation for the same operation do not count
separately. -/
noncomputable def mpsCount (G H : Genome n) : ℕ :=
  Set.ncard {p : (scaj n).Walk G H | p.length = (scaj n).dist G H}

/-- Number of genomes minimizing the sum of SCoJ distances from the listed genomes. Repeated
inputs contribute with their multiplicities; each minimizing genome counts once. -/
noncomputable def medianCount (gs : List (Genome n)) : ℕ :=
  let score := fun M => (gs.map fun G => (scoj n).dist G M).sum
  Set.ncard {M : Genome n | ∀ H, score M ≤ score H}

open Classical in
/-- Read an adjacency list on `n` genes. Each pair must list its smaller endpoint first and both
endpoints must be below `2n`. Repeated pairs and intersecting adjacencies are invalid. -/
noncomputable def readGenome (n : ℕ) (es : List (ℕ × ℕ)) : Option (Genome n) :=
  let G := Complexity.Karp.edgeGraph (2 * n) es
  if h : es.Nodup ∧ (∀ e ∈ es, e.1 < e.2 ∧ e.2 < 2 * n) ∧ IsGenome G then
    some ⟨G, h.2.2⟩
  else none

/-- Decode the canonical bitstring of a pair: a unary gene set (`n` true bits) and a list of
adjacency lists on those genes, with binary endpoint indices. Reject noncanonical encodings,
false entries in the unary field and invalid adjacency lists. -/
noncomputable def decodeGenomes (x : List Bool) : Option ((n : ℕ) × List (Genome n)) := do
  let i ← bitDecode (α := List Bool × List (List (ℕ × ℕ))) x
  guard (bitEncode i = x ∧ ∀ b ∈ i.1, b = true)
  let gs ← i.2.mapM (readGenome i.1.length)
  return ⟨i.1.length, gs⟩

/-- Pairwise Rearrangement on bitstrings: count shortest SCaJ scenarios from the first genome to
the second. Invalid encodings and lists of length other than two give zero. -/
noncomputable def pairwiseRearrangement (x : List Bool) : ℕ :=
  match decodeGenomes x with
  | some ⟨_, [G, H]⟩ => mpsCount G H
  | _ => 0

/-- Number of SCoJ medians on bitstrings. Invalid encodings and lists of fewer than three
genomes give zero. -/
noncomputable def countMedians (x : List Bool) : ℕ :=
  match decodeGenomes x with
  | some ⟨_, gs⟩ => if 3 ≤ gs.length then medianCount gs else 0
  | none => 0

end Cslib.Bioinformatics.Rearrangement.SingleCut
