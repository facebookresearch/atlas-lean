/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Domains.Biology.Phylogenetics.LeafDepthMetaconcept
public import Mathlib.Data.Multiset.Sort
import Domains.Biology.Phylogenetics.StarTreeLeafDepthMetaconcept

/-!
# The leaf depth sequence of a rooted tree

`leafDepthMetaconcept_spec` expresses the leaf depth metaconcept as a sum over the sorted
sequence of depths and proves that both are invariant under root-preserving isomorphisms.
-/

@[expose] public section

namespace WantedExt.Biology.LeafDepthMetaconceptWanted

open scoped BigOperators NNReal

/-- The ascending list of all leaf depths, retaining repeated depths. -/
noncomputable def leafDepthSequence {V : Type*} [Fintype V] (G : Digraph V)
    [DecidableRel G.Adj] (r : V) : List ℕ :=
  (G.leaves.val.map (leafDepth G r)).sort (· ≤ ·)

private theorem leafDepth_equiv {V W : Type*} (G : Digraph V) (H : Digraph W) (e : V ≃ W)
    (hadj : ∀ u v, G.Adj u v ↔ H.Adj (e u) (e v)) (r x : V) :
    leafDepth G r x = leafDepth H (e r) (e x) := by
  -- Relabelling paths preserves the entire set of candidate lengths for the infimum.
  unfold leafDepth
  apply congrArg sInf
  ext d
  simp only [Set.mem_ofPred_eq, (List.map_surjective_iff.mpr e.surjective).exists,
    Digraph.paths, List.isChain_map, ← hadj, List.nodup_map_iff e.injective,
    List.head?_map, List.getLast?_map, Option.map_eq_some_iff, e.injective.eq_iff,
    exists_eq_right, List.length_map]

private theorem leafDepthMetaconcept_eq_sum_sequence {V : Type*} [Fintype V] (G : Digraph V)
    [DecidableRel G.Adj] (r : V) (f : ℝ≥0 → ℝ) :
    leafDepthMetaconcept G r f = ((leafDepthSequence G r).map fun d => f (d : ℝ≥0)).sum := by
  rw [bind_pure_comp]
  change leafDepthMetaconcept G r f = ((List.map (fun d : ℕ => (d : ℝ≥0))
    (leafDepthSequence G r)).map f).sum
  rw [List.map_map, ← Multiset.sum_coe, ← Multiset.map_coe, leafDepthSequence,
    Multiset.sort_eq, Multiset.map_map]
  rfl

open WantedExt.Biology.StarTreeLeafDepthMetaconceptWanted

/-- **Leaf depth sequence and the leaf depth metaconcept on tree shapes.** For a finite rooted tree
with `n ≥ 1` leaves and no vertex with exactly one child, the leaf depth sequence is ascending, has
`n` entries with multiplicities, and the first-order leaf depth metaconcept is both the sum over
leaves and the sum over this sequence. It is unchanged by any root-preserving digraph isomorphism,
so defines a statistic on tree shapes, including its restriction to binary tree shapes. When
`n = 1`, its value is `f 0`; when `n ≥ 2`, all leaf depths are at least one.

Finite vertex types represent the finite rooted trees in the source. Depth counts
edges, and `f : ℝ≥0 → ℝ` is arbitrary, allowing negative values and the depth-zero
one-vertex tree. The binary restriction is the instance in which every vertex has
zero or two children.

Source: M. Fischer, T. N. Hamann and K. Wicke, "Metaconcepts of rooted tree balance",
Bulletin of Mathematical Biology 87(9) (2025), 134, Section 2.1 (pp. 3–8),
Proposition 3.36 (p. 45), https://doi.org/10.1007/s11538-025-01509-y. -/
theorem leafDepthMetaconcept_spec {V W : Type*} [Fintype V] [Fintype W]
    (G : Digraph V) [DecidableRel G.Adj] (r : V) (n : ℕ)
    (hrooted : G.IsRootedTree r)
    (hbranch : ∀ v, (Finset.univ.filter (G.Adj v)).card ≠ 1)
    (hn : 1 ≤ n) (hleaves : G.leaves.card = n) (f : ℝ≥0 → ℝ) :
    (leafDepthSequence G r).Pairwise (· ≤ ·) ∧
    (leafDepthSequence G r).length = n ∧
    (↑(leafDepthSequence G r) : Multiset ℕ) = G.leaves.val.map (leafDepth G r) ∧
    leafDepthMetaconcept G r f =
      ∑ x ∈ G.leaves, f (leafDepth G r x : ℝ≥0) ∧
    leafDepthMetaconcept G r f =
      ((leafDepthSequence G r).map fun d => f (d : ℝ≥0)).sum ∧
    (∀ (H : Digraph W) [DecidableRel H.Adj] (s : W) (e : V ≃ W),
      e r = s → (∀ u v, G.Adj u v ↔ H.Adj (e u) (e v)) →
      leafDepthSequence G r = leafDepthSequence H s ∧
      leafDepthMetaconcept G r f = leafDepthMetaconcept H s f) ∧
    (n = 1 → leafDepthMetaconcept G r f = f 0) ∧
    (∀ x ∈ G.leaves, leafDepth G r x = 0 ↔ n = 1) ∧
    (2 ≤ n → ∀ x ∈ G.leaves, 1 ≤ leafDepth G r x) := by
  classical
  have hpos : 2 ≤ n → ∀ x ∈ G.leaves, 1 ≤ leafDepth G r x := by
    intro hn₂ x hx
    have hr := root_not_leaf G r hrooted (hleaves.symm ▸ hn₂)
    exact depth_pos G r x hrooted (fun he => hr (he ▸ hx))
  have hzero : ∀ x ∈ G.leaves, leafDepth G r x = 0 ↔ n = 1 := by
    intro x hx
    constructor
    · intro hz
      exact (hn.eq_or_lt.resolve_right fun h => Nat.ne_of_gt (hpos h x hx) hz).symm
    · intro h
      rw [singleton_tree G r hrooted hbranch (hleaves.trans h) x, depth_root]
  refine ⟨Multiset.pairwise_sort _ _, ?_, Multiset.sort_eq _ _, rfl,
    leafDepthMetaconcept_eq_sum_sequence G r f, ?_, ?_, hzero, hpos⟩
  · simpa [leafDepthSequence] using hleaves
  · intro H _ s e her hadj
    subst s
    have hmap : G.leaves.map e.toEmbedding = H.leaves := by
      ext y
      obtain ⟨x, rfl⟩ := e.surjective y
      rw [Finset.mem_map_equiv, e.symm_apply_apply, Digraph.mem_leaves, Digraph.mem_leaves,
        e.surjective.forall]
      simp only [hadj]
    have hseq : leafDepthSequence G r = leafDepthSequence H (e r) := by
      unfold leafDepthSequence
      rw [← hmap, Finset.map_val, Multiset.map_map]
      congr 1
      exact Multiset.map_congr rfl fun x _ => leafDepth_equiv G H e hadj r x
    refine ⟨hseq, ?_⟩
    rw [leafDepthMetaconcept_eq_sum_sequence, leafDepthMetaconcept_eq_sum_sequence, hseq]
  · intro h
    obtain ⟨x, hx⟩ := Finset.card_eq_one.mp (hleaves.trans h)
    have hz := (hzero x (by simp [hx])).mpr h
    simp [leafDepthMetaconcept, hx, hz]

end WantedExt.Biology.LeafDepthMetaconceptWanted
