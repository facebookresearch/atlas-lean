/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Combinatorics.Digraph.WeightedCaroWei
public import Mathlib.Combinatorics.SimpleGraph.Clique
public import MathlibExt.Combinatorics.PlanarOrientedAcyclicThreeFifths
public import Mathlib.Algebra.Order.Field.Rat
public meta import Mathlib.Algebra.Order.Field.Rat
import Mathlib.Combinatorics.SimpleGraph.Finite
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# A weighted Caro–Wei bound for directed graphs: tests

* An exhaustive executed check over `ℚ`: for each of the `64` loopless directed graphs on three
  vertices and each of the `27` weight vectors in `{0, 1, 2}³`, the largest size of a vertex set
  in which every nonempty subset has a vertex that no other vertex of the subset points to is at
  least `∑ i, p i / P i`. It throws otherwise.
* The directed `3`-cycle with unit weights: the bound gives an acyclic set of size `2`, while the
  underlying undirected triangle has no independent set of size `2`.
* For a loopless directed graph on a vertex type in `Type`, the set found is acyclic in the sense
  of `IsAcyclicInduced` (acyclic vertex sets of a digraph).
* For a simple graph, seen as a directed graph with edges in both directions, the acyclic sets are
  the independent sets, so the bound gives an independent set `S` with
  `∑ v, p v / (p v + ∑_{u adjacent to v} p u) ≤ #S`, so the sum is at most the independence
  number; with unit weights this is the reciprocal degree-sum bound `∑ v, 1 / (deg v + 1) ≤ #S`.
-/

@[expose] public section

set_option autoImplicit false

namespace MathlibExtTest.Combinatorics.Digraph.WeightedCaroWei

open Finset

/-! ### Exhaustive check on three vertices -/

/-- Edge `j → i` in the digraph coded by bit `3 j + i` of `code` (loops excluded). -/
private meta def edge (code : Nat) (j i : Nat) : Bool :=
  j != i && (code >>> (3 * j + i)) % 2 == 1

/-- Every nonempty subset of the vertex set coded by `mask` has a vertex that no other vertex of
the subset points to. -/
private meta def sourceAcyclic (code mask : Nat) : Bool :=
  (List.range 8).all fun T =>
    T &&& mask != T || T == 0 ||
      (List.range 3).any fun i =>
        (T >>> i) % 2 == 1 &&
          (List.range 3).all fun j => (T >>> j) % 2 == 0 || j == i || !edge code j i

private meta def popcount (m : Nat) : Nat := (List.range 3).foldl (fun s i => s + (m >>> i) % 2) 0

#eval do
  let mut checks := 0
  for code in [0:512] do
    -- one code per loopless digraph: the diagonal bits are zero
    unless code &&& (1 + 16 + 256) == 0 do continue
    let best := (List.range 8).foldl
      (fun b mask => if sourceAcyclic code mask then max b (popcount mask) else b) 0
    for w in [0:27] do
      let p : Nat → ℚ := fun i => ((w / 3 ^ i) % 3 : Nat)
      let P : Nat → ℚ := fun i =>
        p i + (List.range 3).foldl (fun s j => if edge code j i then s + p j else s) 0
      let sum := (List.range 3).foldl (fun s i => if P i = 0 then s else s + p i / P i) 0
      unless sum ≤ best do
        throw (IO.userError s!"digraph {code}, weights {w}: sum {sum} exceeds {best}")
      checks := checks + 1
  IO.println s!"weighted directed Caro–Wei: {checks} exhaustive checks passed"

/-! ### The directed 3-cycle -/

/-- The directed cycle `0 → 1 → 2 → 0`. -/
def cycle3 : _root_.Digraph (Fin 3) := ⟨fun j i => i = j + 1⟩

instance : DecidableRel cycle3.Adj := fun j i => inferInstanceAs (Decidable (i = j + 1))

/-- With unit weights each vertex has weight `2`, the sum is `3/2`, and the acyclic set has at
least `2` vertices. -/
example : ∃ A : Finset (Fin 3),
    (_root_.Digraph.mk fun j i => j ∈ A ∧ i ∈ A ∧ j ≠ i ∧ cycle3.Adj j i).IsAcyclic ∧
      2 ≤ A.card := by
  obtain ⟨A, hA, hsum⟩ :=
    _root_.Digraph.exists_isAcyclic_sum_div_le_card cycle3 (p := fun _ => (1 : ℝ))
      (fun _ => zero_le_one)
  refine ⟨A, hA, ?_⟩
  have hcard : ∀ i : Fin 3, (univ.filter fun j => j ≠ i ∧ cycle3.Adj j i).card = 1 := by decide
  have h32 : (3 : ℝ) / 2 ≤ A.card := by
    simp only [sum_const, nsmul_eq_mul, mul_one, hcard] at hsum
    norm_num at hsum
    linarith
  by_contra h
  have h1 : (A.card : ℝ) ≤ 1 := by exact_mod_cast (show A.card ≤ 1 by omega)
  linarith

/-! ### Acyclic vertex sets of a loopless digraph -/

open MathlibExt.Combinatorics.PlanarOrientedAcyclicThreeFifthsWanted in
/-- For a loopless digraph, the set is an acyclic vertex set in the sense of
`IsAcyclicInduced`, which forbids closed walks inside the set, loops included. -/
example {V : Type} [Fintype V] [DecidableEq V] (G : _root_.Digraph V) [DecidableRel G.Adj]
    (hloop : ∀ v, ¬ G.Adj v v) {p : V → ℝ} (hp : ∀ v, 0 ≤ p v) :
    ∃ A : Finset V, IsAcyclicInduced G A ∧
      ∑ i, p i / (p i + ∑ j ∈ univ.filter (fun j => j ≠ i ∧ G.Adj j i), p j) ≤ A.card := by
  obtain ⟨A, hA, hsum⟩ := _root_.Digraph.exists_isAcyclic_sum_div_le_card G hp
  refine ⟨A, fun v hv => hA v ?_, hsum⟩
  exact Relation.TransGen.mono (r := inducedRelation G A)
    (p := fun j i => j ∈ A ∧ i ∈ A ∧ j ≠ i ∧ G.Adj j i)
    (fun a b h => ⟨h.1, h.2.1, fun hab => hloop a (hab ▸ h.2.2), h.2.2⟩) v v hv

/-! ### Simple graphs -/

variable {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]

/-- A simple graph as a directed graph with edges in both directions. -/
def toDigraph : _root_.Digraph V := ⟨G.Adj⟩

instance : DecidableRel (toDigraph G).Adj := inferInstanceAs (DecidableRel G.Adj)

/-- The bound for a simple graph: an independent set `S` with
`∑ v, p v / (p v + ∑_{u adjacent to v} p u) ≤ #S`. -/
theorem exists_isIndepSet_weighted {p : V → ℝ} (hp : ∀ v, 0 ≤ p v) :
    ∃ S : Finset V, G.IsIndepSet (S : Set V) ∧
      ∑ v, p v / (p v + ∑ u ∈ G.neighborFinset v, p u) ≤ S.card := by
  obtain ⟨A, hA, hsum⟩ := _root_.Digraph.exists_isAcyclic_sum_div_le_card (toDigraph G) hp
  refine ⟨A, fun u hu v hv huv hadj => ?_, ?_⟩
  · -- the edges `u → v` and `v → u` would form a directed cycle inside `A`
    have h1 : (_root_.Digraph.mk fun j i => j ∈ A ∧ i ∈ A ∧ j ≠ i ∧
        (toDigraph G).Adj j i).Adj u v := ⟨hu, hv, huv, hadj⟩
    have h2 : (_root_.Digraph.mk fun j i => j ∈ A ∧ i ∈ A ∧ j ≠ i ∧
        (toDigraph G).Adj j i).Adj v u := ⟨hv, hu, huv.symm, G.adj_symm hadj⟩
    exact hA u (Relation.TransGen.tail (Relation.TransGen.single h1) h2)
  · have hset : ∀ v, univ.filter (fun j => j ≠ v ∧ (toDigraph G).Adj j v) = G.neighborFinset v :=
      fun v => by
        ext j
        rw [mem_filter, SimpleGraph.mem_neighborFinset]
        constructor
        · rintro ⟨-, -, h⟩
          exact G.adj_symm h
        · intro h
          exact ⟨mem_univ j, (G.ne_of_adj h).symm, G.adj_symm h⟩
    simpa only [hset] using hsum

/-- The weighted sum is at most the independence number. -/
example {p : V → ℝ} (hp : ∀ v, 0 ≤ p v) :
    ∑ v, p v / (p v + ∑ u ∈ G.neighborFinset v, p u) ≤ G.indepNum := by
  obtain ⟨S, hS, hsum⟩ := exists_isIndepSet_weighted G hp
  exact hsum.trans (by exact_mod_cast hS.card_le_indepNum)

/-- With unit weights: an independent set `S` with `∑ v, 1 / (deg v + 1) ≤ #S`. -/
example : ∃ S : Finset V, G.IsIndepSet (S : Set V) ∧
    ∑ v, (1 : ℝ) / (G.degree v + 1) ≤ S.card := by
  obtain ⟨S, hS, hsum⟩ := exists_isIndepSet_weighted G (p := fun _ => (1 : ℝ)) fun _ => zero_le_one
  refine ⟨S, hS, ?_⟩
  simpa only [sum_const, nsmul_eq_mul, mul_one, SimpleGraph.card_neighborFinset_eq_degree,
    add_comm (1 : ℝ)] using hsum

end MathlibExtTest.Combinatorics.Digraph.WeightedCaroWei
