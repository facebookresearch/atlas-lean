/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Batteries.Util.ProofWanted
public import Mathlib.Combinatorics.Digraph.Orientation
public import Mathlib.Combinatorics.SimpleGraph.Metric
public import MathlibExt.Combinatorics.Digraph.FiniteDAG

/-! # Head moves on tiers of binary phylogenetic networks -/

@[expose] public section

namespace WantedExt.Biology.HeadMoveTiersWanted

universe u

-- The indegree and outdegree of a vertex in a finite digraph, in that order.
@[nolint docBlame]
noncomputable def degrees {V : Type*} [Finite V] (G : Digraph V) (v : V) : ℕ × ℕ :=
  (Nat.card {w // G.Adj w v}, Nat.card {w // G.Adj v w})

-- A finite simple directed acyclic network on leaf labels `X`, with vertices indexed by `Fin size`.
@[nolint docBlame]
structure BinaryNetwork (X : Type u) where
  -- The number of vertices.
  size : ℕ
  -- The directed edges, oriented from parent to child.
  graph : Digraph (Fin size)
  -- The root.
  root : Fin size
  -- The leaf at each label.
  leaf : X ↪ Fin size
  -- The network has no directed cycle.
  acyclic : graph.IsAcyclic
  -- The root has a single outgoing edge and no incoming edge.
  root_degrees : degrees graph root = (0, 1)
  -- The labelled vertices are exactly the leaves.
  leaf_degrees : ∀ v, v ∈ Set.range leaf ↔ degrees graph v = (1, 0)
  -- Every non-root vertex is a leaf, a split or a reticulation.
  other_degrees : ∀ v, v ≠ root →
    degrees graph v = (1, 0) ∨ degrees graph v = (1, 2) ∨ degrees graph v = (2, 1)

-- An isomorphism preserves directed edges and leaf labels, and hence the root as well.
@[nolint docBlame]
def BinaryNetwork.Isomorphic {X : Type u} (N M : BinaryNetwork X) : Prop :=
  ∃ e : Fin N.size ≃ Fin M.size,
    (∀ a b, N.graph.Adj a b ↔ M.graph.Adj (e a) (e b)) ∧
    ∀ x, e (N.leaf x) = M.leaf x

-- Tier `k` consists of the networks with exactly `k` reticulations.
@[nolint docBlame]
def Tier (X : Type u) (k : ℕ) :=
  {N : BinaryNetwork X // Nat.card {v // degrees N.graph v = (2, 1)} = k}

-- Delete `u → v` and subdivide `s → t` at the fresh vertex `none`; old vertices are `some`.
@[nolint docBlame]
def subdivideAfterDeletion {V : Type*} (G : Digraph V) (u v s t : V) : Digraph (Option V) where
  Adj
    | some a, some b => G.Adj a b ∧ ¬ (a = u ∧ b = v) ∧ ¬ (a = s ∧ b = t)
    | some a, none => a = s
    | none, some b => b = t
    | none, none => False

-- A head move to `M` bounded by the undirected distance just after deletion and subdivision.
-- Suppression and reattachment may not introduce parallel edges or change leaf labels.
@[nolint docBlame]
def HeadMoveWithin {X : Type u} (bound : ℕ∞) (N M : BinaryNetwork X) : Prop :=
  ∃ u v s t : Fin N.size,
    N.graph.Adj u v ∧ N.graph.Adj s t ∧ (u, v) ≠ (s, t) ∧
    let H := subdivideAfterDeletion N.graph u v s t
    H.toSimpleGraphInclusive.edist (some v) none ≤ bound ∧
    degrees H (some v) = (1, 1) ∧
    let W := {w : Option (Fin N.size) // w ≠ some v}
    ∃ (p q : W) (e : W ≃ Fin M.size),
      H.Adj p.val (some v) ∧ H.Adj (some v) q.val ∧ ¬ H.Adj p.val q.val ∧
      let J (a b : Option (Fin N.size)) := H.Adj a b ∨ (a = p.val ∧ b = q.val)
      ¬ J (some u) none ∧
      (∀ a b : W, M.graph.Adj (e a) (e b) ↔
        J a.val b.val ∨ (a.val = some u ∧ b.val = none)) ∧
      ∀ x, ∃ h : some (N.leaf x) ≠ some v, e ⟨some (N.leaf x), h⟩ = M.leaf x

-- An unrestricted head move, up to leaf-preserving isomorphism of the result.
@[nolint docBlame]
def HeadMove {X : Type u} : BinaryNetwork X → BinaryNetwork X → Prop :=
  HeadMoveWithin ⊤

-- A distance-`d` head move has old and new heads at undirected distance at most `d + 1`.
@[nolint docBlame]
def DistanceHeadMove {X : Type u} (d : ℕ) : BinaryNetwork X → BinaryNetwork X → Prop :=
  HeadMoveWithin ((d : ℕ∞) + 1)

-- Exactly `m` moves of kind `R` in tier `k`, ending at a network isomorphic to `M`.
@[nolint docBlame]
def MoveChain {X : Type u} {k : ℕ} (R : BinaryNetwork X → BinaryNetwork X → Prop)
    (m : ℕ) (N M : Tier X k) : Prop :=
  ∃ S : Fin (m + 1) → Tier X k,
    S 0 = N ∧ (S (Fin.last m)).val.Isomorphic M.val ∧
    ∀ i : Fin m, R (S i.castSucc).val (S i.succ).val

/-- **Connectivity and diameter of network tiers under head moves.** A binary phylogenetic network
is a finite directed acyclic graph without parallel edges. Its unique root has indegree and
outdegree `(0, 1)`; its leaves have `(1, 0)` and are labelled bijectively by the label set. All
other vertices are splits `(1, 2)` or reticulations `(2, 1)`. Tier `k` consists of networks with
exactly `k` reticulations.

To move the head of `u → v`, delete that edge and subdivide a different edge at a fresh vertex
`v'`. Suppress `v` by joining its sole parent to its sole child, then add `u → v'`. A move is
allowed only when the result is again a binary network on the same labelled leaves. A distance-`d`
move requires undirected distance at most `d + 1` from `v` to `v'` after deletion and subdivision,
before suppression and reattachment. Move sequences compare endpoints up to isomorphism
preserving every leaf label, so already isomorphic networks are joined in zero steps.

Janssen states that on any set of `n ≥ 2` labels, networks in each positive tier `k` can be joined
within that tier by head moves and even by distance-2 head moves. In some positive tier on some set
of at least two labels, a pair cannot be joined using only distance-1 head moves. Unrestricted
head moves join any two networks in a positive tier in at most `6n + 6k - 4` steps, giving a
diameter of order `O(n + k)`. A network of tier zero admits no head move.

Source: [R. Janssen, *Heading in the right direction? Using head moves to traverse phylogenetic
network space* (Definitions 5 and 9–10, Section 4.1, Lemmas 29–30 and Theorems 1, 2 and 5)
(not read; unverified)][janssen2018headmoves]. -/
theorem_wanted headMoveTierConnectivityAndDiameter :
    (∀ (X : Type u) [Finite X], 2 ≤ Nat.card X → ∀ k : ℕ, 0 < k → ∀ N M : Tier X k,
      (∃ m, MoveChain HeadMove m N M) ∧ (∃ m, MoveChain (DistanceHeadMove 2) m N M)) ∧
    (∃ n k : ℕ, 2 ≤ n ∧ 0 < k ∧ ∃ N M : Tier (Fin n) k,
      ¬ ∃ m, MoveChain (DistanceHeadMove 1) m N M) ∧
    (∀ (X : Type u) [Finite X], 2 ≤ Nat.card X → ∀ k : ℕ, 0 < k → ∀ N M : Tier X k,
      ∃ m ≤ 6 * Nat.card X + 6 * k - 4, MoveChain HeadMove m N M) ∧
    (∀ (X : Type u) [Finite X], 2 ≤ Nat.card X → ∀ (N : Tier X 0) (M : BinaryNetwork X),
      ¬ HeadMove N.val M)

end WantedExt.Biology.HeadMoveTiersWanted
