/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Algebra.BigOperators.Pi
public import Mathlib.Algebra.Group.Action.Pi
public import Mathlib.Algebra.Ring.Defs
public import Mathlib.Data.Fintype.Card
import Mathlib.Algebra.Group.Action.Defs
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Combinatorics.Enumerative.DoubleCounting
import Mathlib.Tactic.Ring

/-!
# Supports of edge vectors along ancestor sets in finite multigraphs

For a finite multigraph given by two endpoint maps `end₁ end₂ : E → V`, let `anc x` be a finite
set of vertices for each vertex `x`; for a rooted tree, the vertices on the path from `x` to the
root, both included, so that `x` lies in the subtree of `u` exactly when `u ∈ anc x`. The edges
with an end point `x` such that `u ∈ anc x` form `subtreeEdges u`.

If every `anc x` has at most `r` vertices, these sets have total size at most `2 r |E|`
(`EndpointMapMultigraph.sum_card_subtreeEdges_le`), since an edge lies in `subtreeEdges u` only
for the `u` in the ancestor sets of its two end points. Hence vectors on the edges that live on
`subtreeEdges u`, except for the `u` of a set `P` of at most `2 r` vertices, have total support
at most `4 r |E|` (`EndpointMapMultigraph.sum_card_edgeSupport_le`), and for a set `M` of edges
and sets `path j` of at most `2 r` vertices, the vertices `u` with an edge `j ∈ M` such that
`j ∈ subtreeEdges u` or `u ∈ path j` number at most `4 r |M|`
(`EndpointMapMultigraph.card_touchedBy_le`). The bounds hold for any sets `anc x`.
-/

@[expose] public section

namespace EndpointMapMultigraph

open Finset

variable {V E : Type*} [DecidableEq V] [Fintype E] (end₁ end₂ : E → V) (anc : V → Finset V)

/-- The edges with an end point `x` such that `u ∈ anc x`. -/
def subtreeEdges (u : V) : Finset E :=
  univ.filter fun e => u ∈ anc (end₁ e) ∨ u ∈ anc (end₂ e)

/-- The edges where `x` is nonzero; their number is Mathlib's `hammingNorm x`. -/
def edgeSupport {K : Type*} [Zero K] [DecidableEq K] (x : E → K) : Finset E :=
  univ.filter fun e => x e ≠ 0

omit [Fintype E] in
/-- The vertices `u` with `j ∈ subtreeEdges u` or `u ∈ path j` for some edge `j ∈ M`. -/
def touchedBy (path : E → Finset V) (M : Finset E) : Finset V :=
  M.biUnion fun j => anc (end₁ j) ∪ anc (end₂ j) ∪ path j

/-- `u ∈ touchedBy path M` iff some `j ∈ M` has `j ∈ subtreeEdges u` or `u ∈ path j`. -/
theorem mem_touchedBy {path : E → Finset V} {M : Finset E} {u : V} :
    u ∈ touchedBy end₁ end₂ anc path M ↔
      ∃ j ∈ M, j ∈ subtreeEdges end₁ end₂ anc u ∨ u ∈ path j := by
  simp only [touchedBy, subtreeEdges, mem_biUnion, mem_union, mem_filter, mem_univ, true_and]

/-- Combinations of rows zero off the edges at `w`, for `u ∈ anc w`, live on `subtreeEdges u`. -/
theorem edgeSupport_sum_subset_subtreeEdges {K : Type*} [Semiring K] [DecidableEq K]
    (row : V → E → K) (hrow : ∀ w e, row w e ≠ 0 → end₁ e = w ∨ end₂ e = w) (c : V → K)
    {u : V} {sub : Finset V} (hsub : ∀ w ∈ sub, u ∈ anc w) :
    edgeSupport (∑ w ∈ sub, c w • row w) ⊆ subtreeEdges end₁ end₂ anc u := by
  intro e he
  simp only [edgeSupport, mem_filter, mem_univ, true_and, Finset.sum_apply, Pi.smul_apply,
    smul_eq_mul] at he
  obtain ⟨w, hw, hne⟩ := exists_ne_zero_of_sum_ne_zero he
  have hrw : row w e ≠ 0 := right_ne_zero_of_mul hne
  simp only [subtreeEdges, mem_filter, mem_univ, true_and]
  rcases hrow w e hrw with h | h
  · exact Or.inl (h ▸ hsub w hw)
  · exact Or.inr (h ▸ hsub w hw)

/-- If every `anc x` has at most `r` vertices, the `subtreeEdges u` have total size `≤ 2 r |E|`. -/
theorem sum_card_subtreeEdges_le [Fintype V] {r : ℕ} (hr : ∀ x, (anc x).card ≤ r) :
    ∑ u, (subtreeEdges end₁ end₂ anc u).card ≤ 2 * r * Fintype.card E := by
  classical
  have h := sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow (s := (univ : Finset V))
    (t := (univ : Finset E)) (r := fun u e => u ∈ anc (end₁ e) ∨ u ∈ anc (end₂ e))
  simp only [bipartiteAbove, bipartiteBelow] at h
  calc ∑ u, (subtreeEdges end₁ end₂ anc u).card
      = ∑ e : E, (univ.filter fun u => u ∈ anc (end₁ e) ∨ u ∈ anc (end₂ e)).card := h
    _ ≤ ∑ _e : E, 2 * r := by
        refine sum_le_sum fun e _ => ?_
        calc (univ.filter fun u => u ∈ anc (end₁ e) ∨ u ∈ anc (end₂ e)).card
            ≤ (anc (end₁ e) ∪ anc (end₂ e)).card := card_le_card fun u hu => by
              simpa only [mem_filter, mem_univ, true_and, mem_union] using hu
          _ ≤ (anc (end₁ e)).card + (anc (end₂ e)).card := card_union_le _ _
          _ ≤ 2 * r := by have := hr (end₁ e); have := hr (end₂ e); omega
    _ = 2 * r * Fintype.card E := by rw [sum_const, card_univ, smul_eq_mul, mul_comm]

/-- `|anc x| ≤ r`, `|P| ≤ 2 r`, `y u` on `subtreeEdges u` off `P` give `∑ |supp y u| ≤ 4 r |E|`. -/
theorem sum_card_edgeSupport_le [Fintype V] {K : Type*} [Zero K] [DecidableEq K] {r : ℕ}
    (hr : ∀ x, (anc x).card ≤ r) (P : Finset V) (hP : P.card ≤ 2 * r) (y : V → E → K)
    (hy : ∀ u ∉ P, edgeSupport (y u) ⊆ subtreeEdges end₁ end₂ anc u) :
    ∑ u, (edgeSupport (y u)).card ≤ 4 * r * Fintype.card E := by
  classical
  have hterm : ∀ u, (edgeSupport (y u)).card
      ≤ (subtreeEdges end₁ end₂ anc u).card + if u ∈ P then Fintype.card E else 0 := by
    intro u
    by_cases hu : u ∈ P
    · simp only [hu, ↓reduceIte]
      exact (card_le_univ _).trans (Nat.le_add_left _ _)
    · simp only [hu, ↓reduceIte, Nat.add_zero]
      exact card_le_card (hy u hu)
  calc ∑ u, (edgeSupport (y u)).card
      ≤ ∑ u, ((subtreeEdges end₁ end₂ anc u).card + if u ∈ P then Fintype.card E else 0) :=
        sum_le_sum fun u _ => hterm u
    _ = ∑ u, (subtreeEdges end₁ end₂ anc u).card + P.card * Fintype.card E := by
        rw [sum_add_distrib, ← sum_filter, sum_const, smul_eq_mul, filter_mem_eq_inter,
          univ_inter]
    _ ≤ 2 * r * Fintype.card E + 2 * r * Fintype.card E :=
        Nat.add_le_add (sum_card_subtreeEdges_le end₁ end₂ anc hr) (Nat.mul_le_mul_right _ hP)
    _ = 4 * r * Fintype.card E := by ring

omit [Fintype E] in
/-- If `|anc x| ≤ r` and `|path j| ≤ 2 r` for `j ∈ M`, then `touchedBy path M` has `≤ 4 r |M|`. -/
theorem card_touchedBy_le {r : ℕ} (hr : ∀ x, (anc x).card ≤ r) {path : E → Finset V}
    {M : Finset E} (hpath : ∀ j ∈ M, (path j).card ≤ 2 * r) :
    (touchedBy end₁ end₂ anc path M).card ≤ 4 * r * M.card := by
  calc (touchedBy end₁ end₂ anc path M).card
      ≤ ∑ j ∈ M, (anc (end₁ j) ∪ anc (end₂ j) ∪ path j).card := card_biUnion_le
    _ ≤ ∑ _j ∈ M, 4 * r := sum_le_sum fun j hj => by
        have h1 := card_union_le (anc (end₁ j) ∪ anc (end₂ j)) (path j)
        have h2 := card_union_le (anc (end₁ j)) (anc (end₂ j))
        have := hr (end₁ j)
        have := hr (end₂ j)
        have := hpath j hj
        omega
    _ = 4 * r * M.card := by rw [sum_const, smul_eq_mul, mul_comm]

end EndpointMapMultigraph
