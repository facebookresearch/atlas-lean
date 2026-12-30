/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Topology.Separation.Hausdorff
public import Mathlib.Topology.Connected.Basic
import Mathlib.Order.Zorn

/-! # Minimal compact sets meeting a family of closed sets -/

@[expose] public section

open Set

namespace IsCompact

universe u

variable {A : Type u} [TopologicalSpace A] [CompactSpace A] [T2Space A]

private theorem connected_intersection {J : Type*} [Nonempty J] {s : J → Set A}
    (hd : Directed (· ⊇ ·) s) (hs : ∀ j, IsClosed (s j)) (hc : ∀ j, IsConnected (s j)) :
    IsConnected (⋂ j, s j) := by
  let K := ⋂ j, s j
  have hK : IsClosed K := isClosed_iInter hs
  refine ⟨nonempty_iInter_of_directed_nonempty_isCompact_isClosed s hd (fun j => (hc j).1)
    (fun j => (hs j).isCompact) hs, isPreconnected_closed_iff.mpr ?_⟩
  intro u v hu hv hcov hKu hKv
  by_contra he
  have hd' : Disjoint (K ∩ u) (K ∩ v) := disjoint_left.mpr fun x hx hy =>
    he ⟨x, hx.1, hx.2, hy.2⟩
  obtain ⟨U, V, hoU, hoV, hU, hV, hUV⟩ := SeparatedNhds.of_isCompact_isCompact
    (hK.inter hu).isCompact (hK.inter hv).isCompact hd'
  have hcover : K ⊆ U ∪ V := fun x hx => (hcov hx).imp (fun h => hU ⟨hx, h⟩) (fun h => hV ⟨hx, h⟩)
  have hdis : Disjoint (U ∪ V)ᶜ K := disjoint_left.mpr fun x hx h => hx (hcover h)
  obtain ⟨j, hj⟩ := (hoU.union hoV).isClosed_compl.isCompact.elim_directed_family_closed s hs
    hdis hd
  have hjcov : s j ⊆ U ∪ V := fun x hx => by
    by_contra hn
    exact disjoint_left.mp hj hn hx
  obtain H | H := (hc j).2.subset_or_subset hoU hoV hUV hjcov
  · obtain ⟨x, hx, hvx⟩ := hKv
    exact disjoint_left.mp hUV (H (mem_iInter.mp hx j)) (hV ⟨hx, hvx⟩)
  · obtain ⟨x, hx, hux⟩ := hKu
    exact disjoint_left.mp hUV (hU ⟨hx, hux⟩) (H (mem_iInter.mp hx j))

private theorem minimal_transversal {J : Type*} (F : J → Set A) (hF : ∀ j, IsClosed (F j))
    (P : Set A → Prop) (hP : ∀ {T : Type u} [Nonempty T] (s : T → Set A),
      Directed (· ⊇ ·) s → (∀ i, IsClosed (s i)) → (∀ i, P (s i)) → P (⋂ i, s i))
    {K : Set A} (hK : IsCompact K) (hp : P K) (hm : ∀ j, (K ∩ F j).Nonempty) :
    ∃ k ⊆ K, Minimal (fun t => IsCompact t ∧ P t ∧ ∀ j, (t ∩ F j).Nonempty) k := by
  classical
  apply zorn_superset_nonempty {t | IsCompact t ∧ P t ∧ ∀ j, (t ∩ F j).Nonempty} _ K
    ⟨hK, hp, hm⟩
  intro C hC hch hne
  have : Nonempty C := hne.to_subtype
  let s (i : C) : Set A := i.1
  have hd : Directed (· ⊇ ·) s := fun i j => by
    obtain hij | hji := hch.total i.2 j.2
    · exact ⟨i, Subset.rfl, hij⟩
    · exact ⟨j, hji, Subset.rfl⟩
  have hs (i : C) : IsClosed (s i) := (hC i.2).1.isClosed
  refine ⟨⋂ i, s i, ⟨(isClosed_iInter hs).isCompact, hP s hd hs (fun i => (hC i.2).2.1), ?_⟩,
    fun t ht => iInter_subset s ⟨t, ht⟩⟩
  intro j
  have hdj : Directed (· ⊇ ·) (fun i => s i ∩ F j) := fun a b => by
    obtain ⟨c, ha, hb⟩ := hd a b
    exact ⟨c, inter_subset_inter ha Subset.rfl, inter_subset_inter hb Subset.rfl⟩
  have hcl (i : C) := (hs i).inter (hF j)
  obtain ⟨x, hx⟩ := nonempty_iInter_of_directed_nonempty_isCompact_isClosed
    (fun i => s i ∩ F j) hdj (fun i => (hC i.2).2.2 j) (fun i => (hcl i).isCompact) hcl
  exact ⟨x, mem_iInter.mpr (fun i => (mem_iInter.mp hx i).1),
    (mem_iInter.mp hx (Classical.choice ‹Nonempty C›)).2⟩

/-- In a compact Hausdorff space, a compact set meeting every member of a family of closed sets
contains a compact set minimal under inclusion among compact sets meeting every member.

Sources: Bauer, Broom and Alonso, Proc. R. Soc. A 475 (2019), 20190355, Appendix B,
Lemma B.2; the closed-set family is abstracted here. -/
theorem exists_minimal_meeting_closed {J : Type*} (F : J → Set A) (hF : ∀ j, IsClosed (F j))
    {K : Set A} (hK : IsCompact K) (hm : ∀ j, (K ∩ F j).Nonempty) :
    ∃ k ⊆ K, Minimal (fun t => IsCompact t ∧ ∀ j, (t ∩ F j).Nonempty) k := by
  simpa using minimal_transversal F hF (fun _ => True) (fun _ _ _ _ => trivial) hK trivial hm

/-- In a compact Hausdorff space, a compact connected set meeting every member of a family of
closed sets contains a set minimal under inclusion among the compact connected sets meeting
every member of the family.

Sources: Bauer, Broom and Alonso, Proc. R. Soc. A 475 (2019), 20190355, Appendix B,
Lemma B.3; the closed-set family is abstracted here. -/
theorem exists_minimal_connected_meeting_closed {J : Type*} (F : J → Set A)
    (hF : ∀ j, IsClosed (F j)) {K : Set A} (hK : IsCompact K) (hc : IsConnected K)
    (hm : ∀ j, (K ∩ F j).Nonempty) :
    ∃ k ⊆ K, Minimal (fun t => IsCompact t ∧ IsConnected t ∧ ∀ j, (t ∩ F j).Nonempty) k :=
  minimal_transversal F hF IsConnected (fun _ => connected_intersection) hK hc hm

/-- In a topological space, suppose a nonempty family `F` of sets admits the following patching:
for disjoint compact `s,t` and any indices `j,k`, there is an index `l` such that on `s`, `F l`
is contained in `F j`, and on `t`, in `F k`. Then any compact set minimal among compact sets
meeting every `F j` is connected.

Sources: Bauer, Broom and Alonso, Proc. R. Soc. A 475 (2019), 20190355, Appendix B, Lemma B.4
(used in Proposition B.5); the local patching property is abstracted here. -/
theorem connected_of_minimal_meeting_of_patch {A J : Type*} [TopologicalSpace A]
    [Nonempty J] (F : J → Set A)
    (patch : ∀ s t : Set A, IsCompact s → IsCompact t → Disjoint s t →
      ∀ j k, ∃ l, s ∩ F l ⊆ F j ∧ t ∩ F l ⊆ F k)
    {K : Set A} (hm : Minimal (fun s => IsCompact s ∧ ∀ j, (s ∩ F j).Nonempty) K) :
    IsConnected K := by
  classical
  obtain ⟨hK, hit⟩ := hm.1
  refine ⟨(hit (Classical.choice ‹Nonempty J›)).mono inter_subset_left,
    isPreconnected_closed_iff.2 ?_⟩
  intro u v hu hv huv hKu hKv
  by_contra hn
  have hd : Disjoint (K ∩ u) (K ∩ v) := disjoint_left.2 fun x h h' => hn ⟨x, h.1, h.2, h'.2⟩
  have missing (s t : Set A) (hs : IsClosed s) (ht : (K ∩ t).Nonempty)
      (hst : Disjoint (K ∩ s) (K ∩ t)) : ∃ j, ¬ ((K ∩ s) ∩ F j).Nonempty := by
    by_contra! hall
    have H := hm.2 ⟨hK.inter_right hs, hall⟩ inter_subset_left
    obtain ⟨x, hx⟩ := ht
    exact disjoint_left.mp hst (H hx.1) hx
  obtain ⟨j, hj⟩ := missing u v hu hKv hd
  obtain ⟨k, hk⟩ := missing v u hv hKu hd.symm
  obtain ⟨l, h₁, h₂⟩ := patch _ _ (hK.inter_right hu) (hK.inter_right hv) hd j k
  obtain ⟨x, hx, hxl⟩ := hit l
  rcases huv hx with h | h
  · exact hj ⟨x, ⟨hx, h⟩, h₁ ⟨⟨hx, h⟩, hxl⟩⟩
  · exact hk ⟨x, ⟨hx, h⟩, h₂ ⟨⟨hx, h⟩, hxl⟩⟩

end IsCompact
