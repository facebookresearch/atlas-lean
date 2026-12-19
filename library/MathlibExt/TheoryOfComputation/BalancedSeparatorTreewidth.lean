/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Combinatorics.SimpleGraph.Basic
public import Mathlib.Data.Finset.Filter
public import MathlibExt.Combinatorics.SimpleGraph.TreeDecomposition
import MathlibExt.Combinatorics.SimpleGraph.TreewidthDuality

/-!
# Balanced separators of size `k + 1` in graphs of treewidth at most `k`

For a finite graph of treewidth at most `k`, every finite marked vertex set has a balanced
separator of size at most `k + 1`. Connected vertex sets containing more than half the marked
vertices form a bramble; tree-width duality supplies a small set meeting all its members.

## References

* Hans L. Bodlaender, Pål Grønås Drange, Markus S. Dregi, Fedor V. Fomin, Daniel Lokshtanov
  and Michał Pilipczuk, "A c^k n 5-Approximation Algorithm for Treewidth",
  SIAM Journal on Computing 45(2) (2016), arXiv:1304.6321.
* Tuukka Korhonen, "A Single-Exponential Time 2-Approximation Algorithm for Treewidth",
  FOCS (2021), arXiv:2104.07463.
-/

@[expose] public section

namespace Cslib.BalancedSeparatorTreewidthWanted

private theorem connected_component_image {V : Type*} (G : SimpleGraph V) (A : Set V)
    (C : (G.induce A).ConnectedComponent) :
    (G.induce (Subtype.val '' C.supp)).Connected := by
  let f : C.toSimpleGraph →g G.induce (Subtype.val '' C.supp) :=
    { toFun := fun x => ⟨x.val.val, ⟨x.val, x.property, rfl⟩⟩
      map_rel' := fun h => h }
  apply SimpleGraph.Connected.map f _ C.connected_toSimpleGraph
  rintro ⟨x, y, hy, rfl⟩
  exact ⟨⟨y, hy⟩, rfl⟩

open Classical in
/-- **Balanced separator of size `k + 1`.** Let `G` be a finite graph of treewidth at most `k`
(that is, `G` has a tree decomposition whose bags all have at most `k + 1` vertices). Then for
every finite set `W` of vertices of `G` there is a set `S` of at most `k + 1` vertices of `G`
such that every connected component of `G - S` contains at most half of the vertices of `W`
(at most `W.card / 2`). Above, a vertex `w` counts toward the component of `u` in `G - S`
exactly when `u` and `w` are joined by a walk of `G` whose support avoids `S`; ranging `u`
over all vertices outside `S` covers every connected component of `G - S`. Finiteness of `G`
is supplied as `[Fintype V]`, matching the finite graphs of the sources.

Sources: Hans L. Bodlaender, Pål Grønås Drange, Markus S. Dregi, Fedor V. Fomin, Daniel
Lokshtanov and Michał Pilipczuk, "A `c^k n` 5-Approximation Algorithm for Treewidth", *SIAM
Journal on Computing* 45(2) (2016), arXiv:1304.6321; Tuukka Korhonen, "A Single-Exponential
Time 2-Approximation Algorithm for Treewidth", *FOCS* (2021), arXiv:2104.07463. -/
public theorem balanced_separator_of_hasTreewidthAtMost {V : Type*} [Fintype V]
    (G : SimpleGraph V) (k : ℕ) (hG : G.HasTreewidthAtMost k) (W : Finset V) :
    ∃ S : Finset V, S.card ≤ k + 1 ∧ ∀ u : V, u ∉ S →
      (Finset.univ.filter fun w => w ∈ W ∧ ∃ p : G.Walk u w, ∀ x ∈ p.support, x ∉ S).card
        ≤ W.card / 2
    := by
  classical
  let B : Set (Set V) := {X | (G.induce X).Connected ∧
    W.card / 2 < (W.filter fun w => w ∈ X).card}
  have hB : G.IsBramble B := by
    refine ⟨fun _ hX => hX.1, ?_⟩
    intro X hX Y hY
    have hcard : W.card < (W.filter fun w => w ∈ X).card +
        (W.filter fun w => w ∈ Y).card := by
      have := hX.2
      have := hY.2
      omega
    obtain ⟨v, hv⟩ := Finset.inter_nonempty_of_card_lt_card_add_card
      (Finset.filter_subset _ _) (Finset.filter_subset _ _) hcard
    exact Or.inl ⟨v, (Finset.mem_filter.mp (Finset.mem_inter.mp hv).1).2,
      (Finset.mem_filter.mp (Finset.mem_inter.mp hv).2).2⟩
  have hn := (MetaMathlibExt.hasTreewidthAtMost_iff_forall_bramble G k).mp hG B hB
  unfold SimpleGraph.IsBramble.OrderGT at hn
  push Not at hn
  obtain ⟨S, hS, hcover⟩ := hn
  refine ⟨S, hS, fun u hu => ?_⟩
  let A : Set V := {x | x ∉ S}
  let C := (G.induce A).connectedComponentMk ⟨u, hu⟩
  let X : Set V := Subtype.val '' C.supp
  have hcount :
      (Finset.univ.filter fun w => w ∈ W ∧ ∃ p : G.Walk u w,
        ∀ x ∈ p.support, x ∉ S).card ≤ (W.filter fun w => w ∈ X).card := by
    apply Finset.card_le_card
    intro w hw
    obtain ⟨hwW, p, hp⟩ := (Finset.mem_filter.mp hw).2
    refine Finset.mem_filter.mpr ⟨hwW, ?_⟩
    refine ⟨⟨w, hp w p.end_mem_support⟩, ?_, rfl⟩
    exact SimpleGraph.ConnectedComponent.sound (p.induce A hp).reachable.symm
  apply hcount.trans
  by_contra! hlarge
  obtain ⟨x, ⟨y, hy, rfl⟩, hxS⟩ := hcover X
    ⟨connected_component_image G A C, hlarge⟩
  exact y.property hxS

end Cslib.BalancedSeparatorTreewidthWanted
