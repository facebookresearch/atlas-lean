/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Data.List.Permutation
public import Mathlib.Data.Finset.Powerset
public import Mathlib.Basic.Real.Basic
public import Mathlib.SetTheory.Cardinal.Finite
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic

/-! # Shared edge orders and reciprocal first choices -/

noncomputable section
open Finset
namespace MathlibExt.Probability.RandomLinkMutualNeighbors

/-- **Mutual choices in increasing edge order.** The cheapest edge is mutual; the
remaining mutual edges are precisely those from the tail disjoint from its endpoints.

Source: Frieze–Karoński (authors' PDF dated 14 December 2026)
[§22.4](https://www.math.cmu.edu/~af1p/Book.pdf) for the symmetric random-link model. -/
@[expose] public def reciprocal : List (Finset ℕ) → Finset (Finset ℕ)
  | [] =>
    ∅
  | e :: l =>
    insert e ((reciprocal l).filter (Disjoint e))

/-- **Strict orders on complete-graph edges.** Each two-label edge occurs once;
the model draws an element of this finite set uniformly.

Source: Frieze–Karoński (authors' PDF dated 14 December 2026)
[§22.4](https://www.math.cmu.edu/~af1p/Book.pdf), replacing iid continuous costs by their induced
strict order. -/
@[expose] public def edgeOrders (n : ℕ) : Finset (List (Finset ℕ)) :=
  ((range n).powersetCard 2).toList.permutations.toFinset

/-- **Cheapest incident edge.** Read the list from least to greatest, returning
none only when the vertex has no incident edge in the list.

Source: Frieze–Karoński (authors' PDF dated 14 December 2026)
[§22.4](https://www.math.cmu.edu/~af1p/Book.pdf). -/
@[expose] public def firstEdge : List (Finset ℕ) → ℕ → Option (Finset ℕ)
  | [], _ =>
    none
  | e :: l, x =>
    if x ∈ e then some e else firstEdge l x

/-- **Uniform probability of an order event.** The denominator counts all strict
orders on the undirected edges, not independent orders at the vertices.

Source: Frieze–Karoński (authors' PDF dated 14 December 2026)
[§22.4](https://www.math.cmu.edu/~af1p/Book.pdf). -/
@[expose] public def probability {n} (P : ↥(edgeOrders n) → Prop) :=
    (Nat.card {o // P o} : ℝ) / (edgeOrders n).card

/-- **Uniform expectation.** Average a statistic of the full random edge order.

Source: Frieze–Karoński (authors' PDF dated 14 December 2026)
[§22.4](https://www.math.cmu.edu/~af1p/Book.pdf). -/
@[expose] public def expectation {n} (f : ↥(edgeOrders n) → ℝ) :=
  (∑ o, f o) / ((edgeOrders n).card : ℝ)

end MathlibExt.Probability.RandomLinkMutualNeighbors
