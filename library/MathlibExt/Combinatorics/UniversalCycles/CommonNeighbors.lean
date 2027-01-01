/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Data.Fintype.Powerset
import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-!
# Common neighborhoods after deleting a sparse family

In the complement of a sparse uniform hypergraph, a vertex fails to extend a given set if
it lies in the set already or if its extension is a deleted edge. Taking the union of these
two kinds of exclusions over all prescribed sets gives an explicit loss bound.
-/

namespace MathlibExt.Combinatorics.UniversalCycles

/-- **Common neighbors after edge deletion.** Let $B$ be a family of deleted sets on $n$
vertices and $T$ a family of $r$-sets. Suppose at most $D$ members of $B$ contain any given
member of $T$. Then at least $n-|T|(r+D)$ vertices extend every member of $T$ by one
vertex to a set outside $B$, with the lower bound truncated at $0$.

Source: [S. Glock, F. Joos, D. Kühn and D. Osthus, *Euler tours in hypergraphs*
(arXiv:1808.07720v2, §1.2, Theorem 2, p. 2, target tour problem; here: typicality after deleting
a walk)][glockJoosKuhnOsthus2020]. -/
public theorem common_neighbors_after_deletion {n r D : ℕ} (B T : Finset (Finset (Fin n)))
    (hsize : ∀ s ∈ T, s.card = r) (hdeg : ∀ s ∈ T, (B.filter (s ⊆ ·)).card ≤ D) :
    n - T.card * (r + D) ≤ (Finset.univ.filter fun x : Fin n ↦
      ∀ s ∈ T, x ∉ s ∧ insert x s ∉ B).card := by
  classical
  let cut (s : Finset (Fin n)) := Finset.univ.filter fun x : Fin n ↦ x ∉ s ∧ insert x s ∈ B
  have hcut (s : Finset (Fin n)) (hs : s ∈ T) : (cut s).card ≤ D := by
    apply le_trans _ (hdeg s hs)
    apply Finset.card_le_card_of_injOn (fun x ↦ insert x s)
    · intro x hx
      exact Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hx).2.2, Finset.subset_insert _ _⟩
    · intro x hx y hy heq
      change insert x s = insert y s at heq
      have hxmem : x ∈ insert y s := heq ▸ Finset.mem_insert_self x s
      exact (Finset.mem_insert.mp hxmem).resolve_right (Finset.mem_filter.mp hx).2.1
  let bad := T.biUnion fun s ↦ s ∪ cut s
  have hbad : bad.card ≤ T.card * (r + D) := by
    calc
      bad.card ≤ ∑ s ∈ T, (s ∪ cut s).card := Finset.card_biUnion_le
      _ ≤ ∑ s ∈ T, (r + D) := Finset.sum_le_sum fun s hs ↦
        (Finset.card_union_le _ _).trans (Nat.add_le_add (hsize s hs).le (hcut s hs))
      _ = _ := by simp
  have hgood : (Finset.univ.filter fun x : Fin n ↦ ∀ s ∈ T, x ∉ s ∧ insert x s ∉ B) =
      Finset.univ \ bad := by
    ext x
    suffices (∀ s ∈ T, x ∉ s ∧ insert x s ∉ B) ↔
        ∀ s ∈ T, x ∉ s ∧ (x ∉ s → insert x s ∉ B) by simpa [bad, cut] using this
    exact ⟨fun h s hs ↦ ⟨(h s hs).1, fun _ ↦ (h s hs).2⟩,
      fun h s hs ↦ ⟨(h s hs).1, (h s hs).2 (h s hs).1⟩⟩
  rw [hgood, Finset.card_sdiff_of_subset (Finset.subset_univ _)]
  simpa only [Finset.card_univ, Fintype.card_fin] using Nat.sub_le_sub_left hbad n

end MathlibExt.Combinatorics.UniversalCycles
