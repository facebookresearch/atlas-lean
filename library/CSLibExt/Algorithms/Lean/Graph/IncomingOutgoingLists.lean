/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Algorithms.Lean.Graph.DirectedAdjacency
public import CSLibExt.Computability.Machines.WordRAM
import Mathlib.Data.List.Nodup

/-!
# Incoming and outgoing lists for graph searches

A pair of adjacency tables records the two directions independently. The word-RAM
specification separates obtaining a reference from inspecting the list it names.
-/

@[expose] public section

set_option autoImplicit false

namespace Cslib.Algorithms.Lean

open Cslib.Computability.Machines

/-- **Incoming and outgoing lists for graph searches.** For a directed edge relation $E$
on $0, …, n-1$, the outgoing list at $i$ contains $j$ exactly once if $E(i,j)$ holds and
zero times otherwise. The incoming list does the same for $E(j,i)$. Each row can have
any order. `IncomingOutgoingLists.Layout` specifies one-word references and a flag array.

Source: [P. Morin, *Open Data Structures: An Introduction* (Athabasca University Press, 2013,
§1.4, pp. 18–19, Chapter 12, pp. 247–248, §12.2, pp. 252–255, and §12.3.1,
pp. 256–257)][morin2013open] (not read; unverified).

Source: [D. Geiger, T. Verma and J. Pearl, *Identifying Independence in Bayesian Networks*
(Networks 20, 1990, §5, Algorithm 2 and the analysis after Theorem 13,
pp. 529–530)][geiger1990identifying] (not read; unverified). -/
structure IncomingOutgoingLists (n : Nat) (E : Fin n → Fin n → Prop) where
  /-- Successors indexed by source. -/
  outgoing : DirectedAdjacency (Fin n)
  /-- Predecessors indexed by target. -/
  incoming : DirectedAdjacency (Fin n)
  /-- No successor occurs twice in a row. -/
  outgoing_nodup : ∀ i, (outgoing.adjacency i).Nodup
  /-- No predecessor occurs twice in a row. -/
  incoming_nodup : ∀ i, (incoming.adjacency i).Nodup
  /-- The outgoing table represents the given edge relation. -/
  outgoing_edge : ∀ i j, outgoing.Edge i j ↔ E i j
  /-- The incoming table represents its converse. -/
  incoming_edge : ∀ i j, incoming.Edge i j ↔ E j i

namespace IncomingOutgoingLists

variable {n w : Nat} {E : Fin n → Fin n → Prop} (L : IncomingOutgoingLists n E)

/-- The incoming table has exactly the edges of the outgoing table's transpose, using
`DirectedAdjacency.edge_transpose` to compare their orientations. -/
theorem incoming_equivalent_transpose :
    L.incoming.SemanticallyEquivalent L.outgoing.transpose :=
  fun i j => (L.incoming_edge i j).trans
    ((L.outgoing_edge j i).symm.trans DirectedAdjacency.edge_transpose.symm)

/-- At any vertex the incoming row is a permutation of the transpose row, which lists
predecessors in vertex order. This uses `List.perm_ext_iff_of_nodup` for the two rows. -/
theorem incoming_perm_transpose (i : Fin n) :
    (L.incoming.adjacency i).Perm (L.outgoing.transpose.adjacency i) :=
  (List.perm_ext_iff_of_nodup (L.incoming_nodup i)
    (L.outgoing.vertices_nodup.filter _)).mpr (L.incoming_equivalent_transpose i)

/-- A row is empty exactly when the vertex has no edge in that direction, by
`List.eq_nil_iff_forall_not_mem` for the outgoing and incoming rows. -/
theorem empty_iff (i : Fin n) :
    (L.outgoing.adjacency i = [] ↔ ∀ j, ¬ E i j) ∧
    (L.incoming.adjacency i = [] ↔ ∀ j, ¬ E j i) :=
  ⟨List.eq_nil_iff_forall_not_mem.trans (forall_congr' fun j => not_congr (L.outgoing_edge i j)),
    List.eq_nil_iff_forall_not_mem.trans (forall_congr' fun j => not_congr (L.incoming_edge i j))⟩

/-- Each edge occurs once in both tables, by `List.count_eq_one_of_mem` on each row. -/
theorem count_of_edge {i j : Fin n} (h : E i j) :
    (L.outgoing.adjacency i).count j = 1 ∧ (L.incoming.adjacency j).count i = 1 :=
  ⟨List.count_eq_one_of_mem (L.outgoing_nodup i) ((L.outgoing_edge i j).mpr h),
    List.count_eq_one_of_mem (L.incoming_nodup j) ((L.incoming_edge j i).mpr h)⟩

/-- A layout for the two tables at word width $w$ encodes indices injectively, stores
one flag per vertex and gives each row a one-word reference to its contents. -/
structure Layout (w : Nat) where
  /-- Distinct vertex indices have distinct word encodings. -/
  vertex : Fin n ↪ BitVec w
  /-- The array of node flags. -/
  flags : Fin n → Bool
  /-- One outgoing list pointer per vertex. -/
  outgoingRef : Fin n → BitVec w
  /-- One incoming list pointer per vertex. -/
  incomingRef : Fin n → BitVec w
  /-- The list denoted by a reference. -/
  contents : BitVec w → List (Fin n)
  /-- Each outgoing reference names the correct row, including its order. -/
  outgoing_eq : ∀ i, contents (outgoingRef i) = L.outgoing.adjacency i
  /-- Each incoming reference names the correct row, including its order. -/
  incoming_eq : ∀ i, contents (incomingRef i) = L.incoming.adjacency i

variable {L}

/-- Fetch the incoming reference if the direction flag is true and the outgoing reference
otherwise. The result is one word, regardless of the number of neighbors. -/
def Layout.fetch (M : L.Layout w) (incoming : Bool) (i : Fin n) : BitVec w :=
  if incoming then M.incomingRef i else M.outgoingRef i

/-- Dereferencing a fetched pointer gives the adjacency row for the requested direction. -/
theorem Layout.fetch_contents (M : L.Layout w) (incoming : Bool) (i : Fin n) :
    M.contents (M.fetch incoming i) =
      (if incoming then L.incoming else L.outgoing).adjacency i := by
  cases incoming
  · exact M.outgoing_eq i
  · exact M.incoming_eq i

/-- Operations charged in the word-RAM convention for $n$ vertices and $w$-bit words.
A fetch denotes `Layout.fetch` alone. Reading entries requires separate accesses. -/
inductive Access (n w : Nat) where
  | read (address : BitVec w)
  | write (address value : BitVec w)
  | compare (a b : BitVec w)
  | readFlag (i : Fin n)
  | writeFlag (i : Fin n) (value : Bool)
  | fetch (incoming : Bool) (i : Fin n)

/-- Every word read, write, comparison, flag access or reference fetch costs one unit. -/
def Access.cost (_access : Access n w) : Nat := 1

/-- For any program, width and memory functions, input and final state, the program
satisfies `WordRAM.RunsIn` at the sum of the unit charges iff it does at the trace length,
by `List.map_const'` and `List.sum_replicate_nat`. This compares budgets only and makes
no assertion that the program implements the trace. -/
theorem runsIn_iff_length (program : List WordRAM.Instruction) (width cells : Nat → Nat)
    (input : Fin n → BitVec (width n)) (s : WordRAM.State (width n) (cells n))
    (trace : List (Access n (width n))) :
    WordRAM.RunsIn program width cells input (trace.map Access.cost).sum s ↔
      WordRAM.RunsIn program width cells input trace.length s := by
  unfold Access.cost
  rw [List.map_const', List.sum_replicate_nat, Nat.mul_one]

end IncomingOutgoingLists

end Cslib.Algorithms.Lean
