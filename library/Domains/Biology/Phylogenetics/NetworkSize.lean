/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.Phylogenetics.TreeOfBlobs
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Logic.Equiv.Sum

/-!
# Vertex and edge counts of rooted binary phylogenetic networks

With $\ell$ leaves and $k$ reticulations, the vertex count $n$ satisfies $n + 1 = 2\ell + 2k$,
and the edge count is $n + k - 1$.
-/

public section

namespace Domains.Biology.Phylogenetics.TreeOfBlobs.RootedBinaryNetwork

/-- In a rooted binary phylogenetic network with $\ell$ leaves and $k$ vertices of indegree two,
the vertex count $n$ satisfies $n + 1 = 2\ell + 2k$. The edge count, including parallel edges
with their multiplicities, is $n + k - 1$ (derived here).

Source: [M. Mansouri, *Counting general phylogenetic networks* (§4.0.2, p. 52)
(not read; unverified)][mansouri2022counting]. -/
theorem card_vertices_and_edges {X V E : Type*} [Finite V] [Finite E]
    (N : RootedBinaryNetwork X V E) {k : ℕ}
    (hk : Nat.card {v // Nat.card {e // N.tgt e = v} = 2} = k) :
    Nat.card V + 1 = 2 * Nat.card X + 2 * k ∧ Nat.card E + 1 = Nat.card V + k := by
  classical
  let _ := Fintype.ofFinite V
  let deg (f : E → V) (v : V) := Nat.card {e // f e = v}
  let mark (p : V → Prop) (v : V) := if p v then 1 else 0
  have sum_deg (f : E → V) : ∑ v, deg f v = Nat.card E := by
    simpa only [deg, Nat.card_sigma] using Nat.card_congr (Equiv.sigmaFiberEquiv f)
  have sum_mark (p : V → Prop) : ∑ v, mark p v = Nat.card {v // p v} := by
    simp [mark, Nat.card_eq_fintype_card, Fintype.card_subtype]
  let hybrid := fun v ↦ deg N.tgt v = 2
  have hhybrid : ∑ v, mark hybrid v = k := (sum_mark hybrid).trans hk
  have hleaf : ∑ v, mark (· ∈ Set.range N.leaf) v = Nat.card X :=
    (sum_mark _).trans (Nat.card_congr (Equiv.ofInjective N.leaf N.leaf_injective)).symm
  -- A reticulation adds one incoming edge and removes one outgoing edge.
  have local_counts (v : V) :
      deg N.tgt v + mark (· = N.root) v = 1 + mark hybrid v ∧
      deg N.src v + mark hybrid v + 2 * mark (· ∈ Set.range N.leaf) v = 2 := by
    by_cases hv : v = N.root
    · subst v
      simp [mark, hybrid, deg, N.mem_range_leaf, N.indeg_root, N.outdeg_root]
    rcases N.degree_cases v hv with h | h | h <;>
      simp [mark, hybrid, deg, N.mem_range_leaf, hv, h.1, h.2]
  have hin := Finset.sum_congr (rfl : (Finset.univ : Finset V) = Finset.univ)
    (fun v _ ↦ (local_counts v).1)
  have hout := Finset.sum_congr (rfl : (Finset.univ : Finset V) = Finset.univ)
    (fun v _ ↦ (local_counts v).2)
  have hroot : ∑ v, mark (· = N.root) v = 1 := by simp [mark]
  simp only [Finset.sum_add_distrib, ← Finset.mul_sum, sum_deg, hroot, hhybrid, hleaf,
    Finset.sum_const, Finset.card_univ, smul_eq_mul, ← Nat.card_eq_fintype_card] at hin hout
  omega

end Domains.Biology.Phylogenetics.TreeOfBlobs.RootedBinaryNetwork
