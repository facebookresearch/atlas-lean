/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import MathlibExt.Combinatorics.SimpleGraph.NashWilliams
public import Mathlib.Algebra.Order.Floor.Div
public import Mathlib.Combinatorics.Digraph.Orientation
public import Mathlib.Data.Finset.Powerset
public import Mathlib.Order.Lattice.Nat

set_option autoImplicit false

namespace WantedExt.ComputerScience.ArboricityHPartitions

open MathlibExt.Combinatorics.SimpleGraph.NashWilliamsWanted

/-- The least number of forests covering all edges if a finite cover exists, and zero
otherwise. -/
public noncomputable def arboricity {V : Type*} (G : SimpleGraph V) : ℕ :=
  sInf {k : ℕ | ∃ C : G.EdgeLabeling (Fin k), IsArboricityColoring C}

/-- A layer assignment is an H-partition of degree bound `A` if each vertex has at most `A`
neighbours in its own or a higher-indexed layer. -/
@[expose] public def IsHPartition {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {ℓ : ℕ} (layer : V → Fin ℓ) (A : ℕ) : Prop :=
  ∀ v : V, ((G.neighborFinset v).filter (fun w => layer v ≤ layer w)).card ≤ A

/-- For distinct identifiers, orient by increasing class index, breaking ties by identifier. -/
@[expose] public def hPartitionOrientation {V : Type*} (G : SimpleGraph V)
    {ℓ : ℕ} (layer : V → Fin ℓ) (id : V → ℕ) : Digraph V where
  Adj v w := G.Adj v w ∧
    (layer v < layer w ∨ (layer v = layer w ∧ id v < id w))

/-- For a finite connected simple graph with distinct identifiers bounded by `n ^ c`,
its arboricity is the minimum number of forests covering its edges. For `n ≥ 2`, it equals
Nash–Williams' maximum ceiling density; taking induced subgraphs suffices, since every subgraph
on a given vertex set has at most the induced subgraph's edges. For `n = 1`, arboricity is zero.
An H-partition of degree bound `A ≥ 1` yields an acyclic orientation of all edges with out-degree
at most `A`, by increasing class index and then identifier. Directed acyclicity means that no
nonempty directed path returns to its starting vertex. The identifier exponent `c` is an explicit
fixed parameter. The customary choice `A = q * arboricity G` with `q > 2` is optional; the result
holds for every H-partition satisfying the stated degree bound.

Source: L. Barenboim and M. Elkin, *Sublogarithmic distributed MIS algorithm for sparse graphs
using Nash-Williams decomposition*, Distributed Computing 22 (2010); PODC 2008. -/
public theorem_wanted arboricity_and_h_partition_orientation
    {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (n Δ c : ℕ) (hcard : Fintype.card V = n) (hconnected : G.Connected)
    (hdegree : G.maxDegree = Δ) (id : V → ℕ) (hinjective : Function.Injective id)
    (hidentifiers : ∀ v : V, 1 ≤ id v ∧ id v ≤ n ^ c)
    (A ℓ : ℕ) (hA : 1 ≤ A) (layer : V → Fin ℓ) (hpartition : IsHPartition G layer A) :
    IsLeast {k : ℕ | ∃ C : G.EdgeLabeling (Fin k), IsArboricityColoring C} (arboricity G) ∧
    (2 ≤ n → arboricity G =
      (((Finset.univ : Finset V).powerset).filter (fun U => 2 ≤ U.card)).sup
        (fun U => (G.induce (U : Set V)).edgeFinset.card ⌈/⌉ (U.card - 1))) ∧
    (n = 1 → arboricity G = 0) ∧
    (hPartitionOrientation G layer id).toSimpleGraphInclusive = G ∧
    (∀ v : V, ¬ Relation.TransGen (hPartitionOrientation G layer id).Adj v v) ∧
    (∀ v : V, ((G.neighborFinset v).filter
      (fun w => layer v < layer w ∨ (layer v = layer w ∧ id v < id w))).card ≤ A)

end WantedExt.ComputerScience.ArboricityHPartitions
