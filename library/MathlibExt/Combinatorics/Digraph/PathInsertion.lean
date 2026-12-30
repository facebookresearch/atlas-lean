/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Combinatorics.Digraph.Basic

/-!
# Inserting a vertex into a directed path

Let `p 0 → p 1 → ⋯ → p (m - 1)` be a sequence of vertices in a digraph and let `x` be a vertex.
If the number of indices `i` with an arc `p i → x` plus the number of indices `i` with an arc
`x → p i` is at least `m + 2`, then some consecutive pair satisfies `p i → x → p (i + 1)`, so `x`
can be inserted between them. This is the counting step behind the Bondy–Thomassen path and cycle
insertion arguments.

The proof is a shifted pigeonhole argument on `Fin m`: the successors of the in-neighbour indices
and the out-neighbour indices cannot be disjoint.

## Main results

* `Digraph.exists_adj_adj_succ_of_card_add_card`: the insertion point exists.
-/

@[expose] public section

open Finset

namespace Digraph

/-- Shifted pigeonhole on `Fin m`: if `#A + #B ≥ m + 2`, then some `i ∈ B` with `i + 1 < m` has its
successor `i + 1` in `A`. -/
private lemma exists_mem_succ_mem_of_card_add_card {m : ℕ} (hm : 2 ≤ m) (A B : Finset (Fin m))
    (h : m + 2 ≤ #A + #B) :
    ∃ (i : Fin m) (hi : i.val + 1 < m), i ∈ B ∧ (⟨i.val + 1, hi⟩ : Fin m) ∈ A := by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le' hm
  obtain ⟨x, hx⟩ := inter_nonempty_of_card_lt_card_add_card
    (subset_univ (A.map Fin.castSuccEmb)) (subset_univ (B.map (Fin.succEmb (n + 2))))
    (by rw [card_univ, Fintype.card_fin, card_map, card_map]; exact h)
  obtain ⟨hA, hB⟩ := mem_inter.mp hx
  obtain ⟨⟨j, hj⟩, hjA, rfl⟩ := mem_map.mp hA
  obtain ⟨i, hiB, hij⟩ := mem_map.mp hB
  have : i.val + 1 = j := congrArg Fin.val hij
  subst j
  exact ⟨i, hj, hiB, hjA⟩

/-- **Path insertion.** Let `p : Fin m → V` list vertices of a digraph `G` (typically a directed
path) and let `x` be a vertex. If the number of indices `i` with `G.Adj (p i) x` plus the number of
indices `i` with `G.Adj x (p i)` is at least `m + 2`, then there is an index `i` with `i + 1 < m`
such that `G.Adj (p i) x` and `G.Adj x (p (i + 1))`, so `x` can be inserted between `p i` and
`p (i + 1)`. -/
theorem exists_adj_adj_succ_of_card_add_card {V : Type*} (G : Digraph V) [DecidableRel G.Adj]
    {m : ℕ} (hm : 2 ≤ m) (p : Fin m → V) (x : V)
    (hdeg : m + 2 ≤ #{i | G.Adj (p i) x} + #{i | G.Adj x (p i)}) :
    ∃ (i : Fin m) (hi : i.val + 1 < m), G.Adj (p i) x ∧ G.Adj x (p ⟨i.val + 1, hi⟩) := by
  obtain ⟨i, hi, hiB, hiA⟩ := exists_mem_succ_mem_of_card_add_card hm
    {i | G.Adj x (p i)} {i | G.Adj (p i) x} (by omega)
  exact ⟨i, hi, (Finset.mem_filter.mp hiB).2, (Finset.mem_filter.mp hiA).2⟩

end Digraph
