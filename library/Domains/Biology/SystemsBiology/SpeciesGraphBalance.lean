/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Combinatorics.Digraph.SignConsistency

/-!
# Consistent spin assignments of connected species graphs

The species graph of a system $\dot x = f(x)$ has a node for each species and an edge
$v_j \to v_i$ labeled $+1$ or $-1$ when $f_i$ depends monotonically on $x_j$. A spin assignment
gives each node a spin $\pm 1$, and it is consistent when every edge $v_j \to v_i$ with label
$J_{ij}$ satisfies $J_{ij} \sigma_i \sigma_j = +1$: the system is then monotone for the orthant
order given by the spins. The balance criterion itself (a consistent spin assignment exists if and
only if every closed undirected chain carries an even number of negative edges) is proved in
`MathlibExt.Combinatorics.Digraph.SignConsistency`, which also shows that any two undirected chains
between the same nodes of such a graph have the same parity. This file proves the remaining
statement of the criterion: on a connected graph, a consistent assignment and its spin flip are the
only consistent assignments. Kamke's comparison theorem for monotone systems and the convergence
results (no attracting periodic orbits, Hirsch's generic convergence, Dancer's unique-equilibrium
theorem) are not formalized.

## Main results

* `consistent_iff_eq_or_eq_neg`: on a connected nonempty signed graph, a consistent spin assignment
  and its spin flip are distinct, and they are the only consistent spin assignments.

## Conventions

The species graph is a signed digraph `G : MetaMathlibExt.LabeledDigraph V E ℤˣ` with the
undirected chains `G.Chain u v` of `MathlibExt.Combinatorics.Digraph.SignConsistency`; connected
means that every `G.Chain u v` is nonempty. A spin assignment is a map `σ : V → ℤˣ`, and its spin
flip is `-σ`. The consistency condition $J_{ij} \sigma_i \sigma_j = +1$ for an edge `e` from
$v_j$ to $v_i$ is written `G.label e = σ (G.src e) * σ (G.tgt e)`, as in
`LabeledDigraph.isSignConsistent_iff`; the two forms are equivalent since spins square to `1`.

## References

* [E. D. Sontag, *Monotone and near-monotone biochemical networks* (sections "The graph associated
  to a system" and "Spin assignments and consistency" (balance criterion, quoting Theorem 3 of
  Harary 1953))][sontag2007monotone] (not read; unverified)
-/

public section

namespace Domains.Biology.SystemsBiology.SpeciesGraphBalance

open MetaMathlibExt

variable {V E : Type*}

/-- **Consistent spin assignments of a connected species graph.** Let $G$ be a directed graph
whose edges $e$ carry labels $J_e = \pm 1$; loops and several edges between the same nodes are
allowed. A spin assignment gives each node $v$ a spin $\sigma_v = \pm 1$; it is consistent when
every edge $e$ from $v_j$ to $v_i$ satisfies $J_e \sigma_i \sigma_j = +1$, so that positive edges
join equal spins and negative edges join opposite spins. Suppose that $G$ has a node and is
connected: any two nodes are joined by an undirected chain, which follows edges of $G$ forward or
backward. If $\sigma$ is a consistent spin assignment, then $\sigma$ and its spin flip $-\sigma$
are distinct, and they are the only consistent spin assignments. So a connected graph with a
consistent spin assignment has exactly two, each the spin flip of the other. The species graph has
neither self-loops nor multiple edges; the statement allows both.

Source: Derived here from the repository page
[Balanced species graphs and orthant monotonicity](https://github.com/facebookresearch/atlas-lean/blob/59c15124e53acaaffcf98f9888fad4b827fa182e/graph/roadmap/Biology/systems-biology/reaction-network-structure/monotone-systems-and-sign-consistency/balanced-species-graphs-and-orthant-monotonicity.md),
which credits [E. D. Sontag, *Monotone and near-monotone biochemical networks* (sections "The
graph associated to a system" and "Spin assignments and consistency" (balance criterion, quoting
Theorem 3 of Harary 1953))][sontag2007monotone] (not read; unverified). -/
theorem consistent_iff_eq_or_eq_neg (G : LabeledDigraph V E ℤˣ) [Nonempty V]
    (hconn : ∀ u v : V, Nonempty (G.Chain u v)) (σ : V → ℤˣ)
    (hσ : ∀ e, G.label e = σ (G.src e) * σ (G.tgt e)) :
    σ ≠ -σ ∧ ∀ τ : V → ℤˣ,
      (∀ e, G.label e = τ (G.src e) * τ (G.tgt e)) ↔ (τ = σ ∨ τ = -σ) := by
  obtain ⟨u0⟩ := ‹Nonempty V›
  refine ⟨fun h => ?_, fun τ => ⟨fun hτ => ?_, ?_⟩⟩
  · have h0 : σ u0 = -σ u0 := congrFun h u0
    rcases Int.units_eq_one_or (σ u0) with h1 | h1 <;> rw [h1] at h0 <;>
      exact absurd h0 (by decide)
  · have hrel : ∀ v, τ v = τ u0 * σ u0 * σ v := fun v => by
      obtain ⟨c⟩ := hconn u0 v
      have h2 := LabeledDigraph.Chain.parity_eq_mul_of_forall hτ c
      rw [LabeledDigraph.Chain.parity_eq_mul_of_forall hσ c] at h2
      calc τ v = τ u0 * τ u0 * τ v := by rw [Int.units_mul_self, one_mul]
        _ = τ u0 * (σ u0 * σ v) := by rw [mul_assoc, ← h2]
        _ = τ u0 * σ u0 * σ v := (mul_assoc _ _ _).symm
    rcases Int.units_eq_one_or (τ u0 * σ u0) with h | h
    · left
      funext v
      rw [hrel v, h, one_mul]
    · right
      funext v
      rw [hrel v, h, Pi.neg_apply, neg_one_mul]
  · rintro (rfl | rfl)
    · exact hσ
    · intro e
      simp only [Pi.neg_apply, neg_mul_neg]
      exact hσ e

end Domains.Biology.SystemsBiology.SpeciesGraphBalance
