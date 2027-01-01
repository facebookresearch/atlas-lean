/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.DCJMedianDefs
public import Mathlib.Data.Fintype.Powerset
public import Mathlib.Data.Fintype.Prod

/-!
# Greedy double-cut-and-join runs

A genome on `N` genes is given by its adjacencies, as in
`MetaMathlibExt.Complexity.NPComplete.DCJMedian`: gene `g` has tail `2g` and head `2g + 1`, and a
genome is a simple graph on the extremities `Fin (2 * N)` in which each extremity lies in at most
one adjacency (`IsGenome`). Here it is also written as a partition of the extremities, the finite
set of its adjacencies `{p, q}` and its telomeres `{p}` (`elements`). A greedy run (`Run`) starts
from the partition of `A`, visits the adjacencies of `B` and then its telomeres, and records the
replacements it makes.

## Main definitions

* `elements`: a genome as a set of pairs and singletons of extremities.
* `Replacement`: one recorded step, by its removed and inserted elements.
* `visitAdjacency`, `visitTelomere`: what a visit to one target element does.
* `Run`: a greedy run from `A` with target `B`, with its visiting orders and its output.

## Main statements

* `existsUnique_mem_elements`, `card_of_mem_elements`: the elements of a genome partition the
  extremities into pairs and singletons.
* `Run.nonempty`: every two genomes on the same genes have a greedy run.
* `Run.eq_nil_of_no_genes`: with no genes, both passes and the output are empty.

## References

* [A. Bergeron, J. Mixtacki and J. Stoye, *A Unifying View of Genome Rearrangements* (§5,
  Algorithm 2, p. 170)][bergeron2006unifying]
-/

@[expose] public section

namespace Cslib.Bioinformatics.Rearrangement.GreedyDCJ

open MetaMathlibExt.Complexity.NPComplete.DCJMedian (IsGenome)

variable {V : Type} [DecidableEq V]

/-- The elements of a genome `G` on the extremities `V`: the pair `{p, q}` for each adjacency `pq`
of `G`, and the singleton `{p}` for each telomere `p`, an extremity in no adjacency. -/
def elements [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj] : Finset (Finset V) :=
  Finset.univ.filter fun u =>
    (∃ p q, G.Adj p q ∧ u = {p, q}) ∨ ∃ p, (∀ x, ¬ G.Adj p x) ∧ u = {p}

/-- The element of the partition `S` containing the extremity `p`, computed as the union of the
elements of `S` that contain `p`. -/
def elementOf (S : Finset (Finset V)) (p : V) : Finset V :=
  (S.filter (p ∈ ·)).biUnion id

/-- One recorded replacement: the set of elements removed from a genome and the set of elements
inserted in their place. -/
@[ext]
structure Replacement (V : Type) where
  /-- The elements taken out of the genome. -/
  removed : Finset (Finset V)
  /-- The elements put into the genome. -/
  inserted : Finset (Finset V)
  deriving DecidableEq

/-- The elements after a replacement: remove the removed elements of `S`, then insert the inserted
ones. -/
def Replacement.apply (S : Finset (Finset V)) (r : Replacement V) : Finset (Finset V) :=
  (S \ r.removed) ∪ r.inserted

/-- The visit to a target adjacency `{p, q}` when the current elements are `S`. Let `u` and `v` be
the elements containing `p` and `q`. If `u = v`, the visit does nothing (`none`). Otherwise it
removes `u` and `v` and inserts `{p, q}`, together with `(u \ {p}) ∪ (v \ {q})` when that set is
nonempty. -/
def visitAdjacency (S : Finset (Finset V)) (e : V × V) : Option (Replacement V) :=
  let u := elementOf S e.1
  let v := elementOf S e.2
  let rest := (u \ {e.1}) ∪ (v \ {e.2})
  if u = v then none
  else some ⟨{u, v}, if rest = ∅ then {{e.1, e.2}} else {{e.1, e.2}, rest}⟩

/-- The visit to a target telomere `{p}` when the current elements are `S`. If `{p}` is one of
them, the visit does nothing (`none`). Otherwise it replaces the element `u` containing `p`, a pair
`{p, r}`, by `{p}` and `u \ {p} = {r}`. -/
def visitTelomere (S : Finset (Finset V)) (p : V) : Option (Replacement V) :=
  let u := elementOf S p
  if {p} ∈ S then none else some ⟨{u}, {{p}, u \ {p}}⟩

/-- The replacements recorded by one pass that starts from the elements `S` and visits the entries
of a list in turn, in execution order. A visit that returns `none` records nothing and leaves the
elements as they are; a visit that returns a replacement records it once, and the pass continues
from the elements after it. -/
def record {α : Type} (visit : Finset (Finset V) → α → Option (Replacement V)) :
    Finset (Finset V) → List α → List (Replacement V)
  | _, [] => []
  | S, a :: l =>
    match visit S a with
    | none => record visit S l
    | some r => r :: record visit (r.apply S) l

/-- A greedy double-cut-and-join run from `A` with target `B`, for genomes `A` and `B` on the same
`N` genes. Genomes are simple graphs on the extremities `Fin (2 * N)` in which each extremity is
adjacent to at most one other; the current genome is kept as its set of adjacencies `{p, q}` and
telomeres `{p}`, and is at first that of `A`. The run makes two passes over `B`, visiting each
element of the given type once, in any order within its pass (`adjacencyOrder`, `telomereOrder`).

1. For an adjacency `{p, q}` of `B`, let `u` and `v` be the elements of the current genome
   containing `p` and `q`. If `u = v`, nothing is done. Otherwise `u` and `v` are removed, `{p, q}`
   is inserted, and so is `(u \ {p}) ∪ (v \ {q})` if it is nonempty; joining two telomeres inserts
   only the pair.
2. For a telomere `{p}` of `B`, nothing is done if `{p}` is in the current genome. Otherwise the
   pair `{p, r}` containing `p` is replaced by `{p}` and `{r}`.

`output` lists the replacements made, those of the first pass and then those of the second, each
once, by its removed and inserted elements, in execution order. A visit that does nothing
contributes no entry.

Source: [A. Bergeron, J. Mixtacki and J. Stoye, *A Unifying View of Genome Rearrangements* (§5,
Algorithm 2, p. 170; for the two-telomere case of its line 5, §2, Definition 1(c), p. 164, and §3,
p. 166)][bergeron2006unifying]. -/
structure Run {N : ℕ} (A B : SimpleGraph (Fin (2 * N))) [DecidableRel A.Adj] where
  /-- The starting graph is a genome. -/
  source_isGenome : IsGenome A
  /-- The target graph is a genome. -/
  target_isGenome : IsGenome B
  /-- The adjacencies of the target in the order of the first pass, each written as an ordered
  pair of its two extremities, in either order. -/
  adjacencyOrder : List (Fin (2 * N) × Fin (2 * N))
  /-- No adjacency is visited twice, in either orientation. -/
  adjacencyOrder_nodup : (adjacencyOrder.map fun e => s(e.1, e.2)).Nodup
  /-- The adjacencies visited are exactly those of the target. -/
  mem_adjacencyOrder : ∀ e, e ∈ adjacencyOrder.map (fun e => s(e.1, e.2)) ↔ e ∈ B.edgeSet
  /-- The telomeres of the target in the order of the second pass. -/
  telomereOrder : List (Fin (2 * N))
  /-- No telomere is visited twice. -/
  telomereOrder_nodup : telomereOrder.Nodup
  /-- The telomeres visited are exactly those of the target. -/
  mem_telomereOrder : ∀ p, p ∈ telomereOrder ↔ ∀ x, ¬ B.Adj p x
  /-- The recorded replacements, in execution order. -/
  output : List (Replacement (Fin (2 * N)))
  /-- The output is the record of the adjacency pass from the elements of `A`, followed by the
  record of the telomere pass from the elements that the adjacency pass leaves. -/
  output_eq : output =
    let first := record visitAdjacency (elements A) adjacencyOrder
    first ++ record visitTelomere (first.foldl Replacement.apply (elements A)) telomereOrder

section Elements

variable [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]

/-- Each extremity lies in exactly one element of a genome. -/
theorem existsUnique_mem_elements (hG : IsGenome G) (p : V) : ∃! u, u ∈ elements G ∧ p ∈ u := by
  simp only [elements, Finset.mem_filter, Finset.mem_univ, true_and]
  by_cases h : ∃ q, G.Adj p q
  · obtain ⟨q, hq⟩ := h
    refine ⟨{p, q}, ⟨Or.inl ⟨p, q, hq, rfl⟩, by simp⟩, ?_⟩
    rintro u ⟨⟨a, b, hab, rfl⟩ | ⟨a, ha, rfl⟩, hp⟩
    · rcases Finset.mem_insert.1 hp with rfl | hp
      · rw [hG _ _ _ hab hq]
      · obtain rfl := Finset.mem_singleton.1 hp
        rw [hG _ _ _ hab.symm hq, Finset.pair_comm]
    · obtain rfl := Finset.mem_singleton.1 hp
      exact absurd hq (ha q)
  · push Not at h
    refine ⟨{p}, ⟨Or.inr ⟨p, h, rfl⟩, by simp⟩, ?_⟩
    rintro u ⟨⟨a, b, hab, rfl⟩ | ⟨a, ha, rfl⟩, hp⟩
    · rcases Finset.mem_insert.1 hp with rfl | hp
      · exact absurd hab (h b)
      · obtain rfl := Finset.mem_singleton.1 hp
        exact absurd hab.symm (h a)
    · rw [Finset.mem_singleton.1 hp]

/-- Each element of a genome is a pair or a singleton. -/
theorem card_of_mem_elements {u : Finset V} (hu : u ∈ elements G) : u.card = 2 ∨ u.card = 1 := by
  obtain ⟨p, q, h, rfl⟩ | ⟨p, -, rfl⟩ := (Finset.mem_filter.1 hu).2
  · exact Or.inl (Finset.card_pair h.ne)
  · exact Or.inr (Finset.card_singleton p)

end Elements

namespace Run

/-- Every two genomes on the same genes have a greedy run from the first to the second. -/
theorem nonempty {N : ℕ} {A B : SimpleGraph (Fin (2 * N))} [DecidableRel A.Adj]
    (hA : IsGenome A) (hB : IsGenome B) : Nonempty (Run A B) := by
  classical
  have h : (B.edgeFinset.toList.map Quot.out).map (fun e => s(e.1, e.2)) =
      B.edgeFinset.toList := by
    rw [List.map_map]
    exact (List.map_congr_left fun e _ => Quot.out_eq e).trans (List.map_id _)
  exact ⟨{
    source_isGenome := hA
    target_isGenome := hB
    adjacencyOrder := B.edgeFinset.toList.map Quot.out
    adjacencyOrder_nodup := by rw [h]; exact Finset.nodup_toList _
    mem_adjacencyOrder := fun e => by rw [h, Finset.mem_toList, SimpleGraph.mem_edgeFinset]
    telomereOrder := (Finset.univ.filter fun p => ∀ x, ¬ B.Adj p x).toList
    telomereOrder_nodup := Finset.nodup_toList _
    mem_telomereOrder := fun p => by simp
    output := _
    output_eq := rfl }⟩

/-- With no genes, both passes visit nothing and the output is empty. -/
theorem eq_nil_of_no_genes {A B : SimpleGraph (Fin (2 * 0))} [DecidableRel A.Adj] (R : Run A B) :
    R.adjacencyOrder = [] ∧ R.telomereOrder = [] ∧ R.output = [] := by
  have h₁ : R.adjacencyOrder = [] := List.eq_nil_iff_forall_not_mem.2 fun e => e.1.elim0
  have h₂ : R.telomereOrder = [] := List.eq_nil_iff_forall_not_mem.2 fun p => p.elim0
  refine ⟨h₁, h₂, ?_⟩
  rw [R.output_eq, h₁, h₂]
  rfl

end Run

end Cslib.Bioinformatics.Rearrangement.GreedyDCJ
