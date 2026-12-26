/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import CSLibExt.Bioinformatics.Phylogenetics.Splits
public import Mathlib.Data.Finset.SymmDiff
public import Mathlib.Order.Lattice.Nat

/-!
# Split incompatibility and majority-rule supertree distances

Orient every edge split away from one fixed taxon common to both trees. Thus `X` and `Y` below
are the *other* taxa. Trees are represented by their cluster hierarchies, including the full
cluster and singletons. These terminal splits cancel in RF distance and never conflict. The
binary hierarchy representation is exact (`isBinaryHierarchy_clusterSet`, `exists_clusterSet_eq`).
An extension has exactly the input hierarchy after pruning; requiring the extension to be binary
allows grafting on edges only, while arbitrary hierarchies also allow grafting on nodes.

The attainment argument retains all compatible supertree clusters. An input cluster not already
represented is lifted to the union of retained clusters having nonempty trace inside it. These
lifts are jointly compatible, and only one new cluster per missing input cluster is needed.
-/

@[expose] public section

namespace Biology.Phylogenetics.Supertree

open MathlibExt.Biology.Phylogenetics.UnrootedTreeCount
open Cslib.Bioinformatics.Phylogenetics.Splits
open scoped symmDiff

variable {α : Type*} [DecidableEq α]

private abbrev Clusters (α : Type*) := Finset (Finset α)
private abbrev Nested (A B : Finset α) := A ⊆ B ∨ B ⊆ A ∨ Disjoint A B

/-- Pruning a cluster family to the retained taxa `Y` takes its distinct nonempty intersections
with `Y`. The common orienting taxon is not listed in `Y`.

Sources: A. Kupczok, *Split-based computation of majority-rule supertrees*, Methods,
“Phylogenetic Background”, https://doi.org/10.1186/1471-2148-11-205. -/
def prune (Y : Finset α) (S : Finset (Finset α)) : Finset (Finset α) :=
  (S.image (· ∩ Y)).erase ∅

/-- Supertree splits conflicting with an input split: after restriction to `Y` the two oriented
clusters overlap, and neither contains the other. The orientation is away from a common taxon.

Sources: A. Kupczok, *Split-based computation of majority-rule supertrees*, Methods,
Theorems 2–3 (the count `B`), https://doi.org/10.1186/1471-2148-11-205. -/
def conflictingSuper (Y : Finset α) (S G : Finset (Finset α)) : Finset (Finset α) :=
  S.filter fun K => ∃ D ∈ G, ¬ (K ∩ Y ⊆ D ∨ D ⊆ K ∩ Y ∨ Disjoint (K ∩ Y) D)

/-- Input splits conflicting with a supertree split: the input cluster and the supertree
cluster restricted to `Y` overlap without containment. Both are oriented away from a common taxon.

Sources: A. Kupczok, *Split-based computation of majority-rule supertrees*, Methods,
Theorems 1–2 (the count `C`), https://doi.org/10.1186/1471-2148-11-205. -/
def conflictingInput (Y : Finset α) (S G : Finset (Finset α)) : Finset (Finset α) :=
  G.filter fun D => ∃ K ∈ S, ¬ (K ∩ Y ⊆ D ∨ D ⊆ K ∩ Y ∨ Disjoint (K ∩ Y) D)

omit [DecidableEq α] in
private theorem nested_symm {A B : Finset α} (h : Nested A B) : Nested B A := by
  rcases h with h | h | h
  · exact Or.inr (Or.inl h)
  · exact Or.inl h
  · exact Or.inr (Or.inr h.symm)

private theorem nested_trace {A B : Finset α} (h : Nested A B) (Y : Finset α) :
    Nested (A ∩ Y) (B ∩ Y) := by
  rcases h with h | h | h
  · exact Or.inl (Finset.inter_subset_inter_right h)
  · exact Or.inr (Or.inl (Finset.inter_subset_inter_right h))
  · exact Or.inr (Or.inr (h.mono Finset.inter_subset_left Finset.inter_subset_left))

private theorem mem_prune {Y D : Finset α} {H : Clusters α} :
    D ∈ prune Y H ↔ D.Nonempty ∧ ∃ K ∈ H, K ∩ Y = D := by
  simp only [prune, Finset.mem_erase, Finset.mem_image, Finset.ne_empty_iff_nonempty]

private theorem trace_mem {Y K : Finset α} {S : Clusters α} (hk : K ∈ S)
    (hn : (K ∩ Y).Nonempty) : K ∩ Y ∈ prune Y S := mem_prune.mpr ⟨hn, K, hk, rfl⟩

private theorem prune_hierarchy {X Y : Finset α} {H : Clusters α} (h : IsHierarchy X H)
    (hy : Y ⊆ X) (hn : Y.Nonempty) : IsHierarchy Y (prune Y H) := by
  refine ⟨mem_prune.mpr ⟨hn, X, h.1, Finset.inter_eq_right.mpr hy⟩, ?_, ?_, ?_⟩
  · intro D hd
    obtain ⟨hne, K, _, rfl⟩ := mem_prune.mp hd
    exact ⟨hne, Finset.inter_subset_right⟩
  · intro y hy'
    exact mem_prune.mpr ⟨Finset.singleton_nonempty _, {y}, h.2.2.1 y (hy hy'),
      Finset.inter_eq_left.mpr (Finset.singleton_subset_iff.mpr hy')⟩
  · intro A ha B hb
    obtain ⟨_, K, hk, rfl⟩ := mem_prune.mp ha
    obtain ⟨_, L, hl, rfl⟩ := mem_prune.mp hb
    exact nested_trace (h.2.2.2 K hk L hl) Y

private theorem binary_max {X : Finset α} {S : Clusters α} (hs : IsBinaryHierarchy X S)
    {H : Clusters α} (hh : IsHierarchy X H) (hsub : S ⊆ H) : S = H := by
  obtain ⟨T, ht, hht⟩ := exists_isBinaryHierarchy_superset (hh.2.1 X hh.1).1 hh.2.1 hh.2.2.2
  have eq : S = T := Finset.eq_of_subset_of_card_le (hsub.trans hht) (by
    have := IsBinaryHierarchy.card_add_one hs
    have := IsBinaryHierarchy.card_add_one ht
    omega)
  exact Finset.Subset.antisymm hsub (eq ▸ hht)

private theorem mem_binary {X D : Finset α} {H : Clusters α} (hh : IsBinaryHierarchy X H)
    (hn : D.Nonempty) (hd : D ⊆ X) (hc : ∀ K ∈ H, Nested D K) : D ∈ H := by
  have hier := IsBinaryHierarchy.isHierarchy hh
  have hh' : IsHierarchy X (insert D H) := by
    refine ⟨Finset.mem_insert_of_mem hier.1, ?_, ?_, ?_⟩
    · intro A ha
      rcases Finset.mem_insert.mp ha with rfl | h
      · exact ⟨hn, hd⟩
      · exact hier.2.1 _ h
    · exact fun x hx => Finset.mem_insert_of_mem (hier.2.2.1 x hx)
    · intro A ha B hb
      rcases Finset.mem_insert.mp ha with hA | hA <;> rcases Finset.mem_insert.mp hb with hB | hB
      · rw [hA, hB]; exact Or.inl le_rfl
      · rw [hA]; exact hc _ hB
      · rw [hB]; exact nested_symm (hc _ hA)
      · exact hier.2.2.2 _ hA _ hB
  rw [binary_max hh hh' (Finset.subset_insert _ _)]
  exact Finset.mem_insert_self _ _

private def liftCluster (Y : Finset α) (H : Clusters α) (D : Finset α) : Finset α :=
  (H.filter fun K => (K ∩ Y).Nonempty ∧ K ∩ Y ⊆ D).biUnion id

private theorem mem_lift {H : Clusters α} {Y D : Finset α} {x : α} :
    x ∈ liftCluster Y H D ↔ ∃ K ∈ H, (K ∩ Y).Nonempty ∧ K ∩ Y ⊆ D ∧ x ∈ K := by
  simp [liftCluster, and_assoc]

private theorem lift_trace {X Y D : Finset α} {H : Clusters α} (hh : IsHierarchy X H)
    (hy : Y ⊆ X) (hd : D ⊆ Y) : liftCluster Y H D ∩ Y = D := by
  ext x
  constructor
  · intro h
    obtain ⟨hx, hy'⟩ := Finset.mem_inter.mp h
    obtain ⟨K, _, _, hk, hx⟩ := mem_lift.mp hx
    exact hk (Finset.mem_inter.mpr ⟨hx, hy'⟩)
  · intro hx
    have ht : {x} ∩ Y = {x} := Finset.inter_eq_left.mpr (Finset.singleton_subset_iff.mpr (hd hx))
    refine Finset.mem_inter.mpr ⟨mem_lift.mpr ⟨{x}, hh.2.2.1 x (hy (hd hx)), ?_, ?_, by simp⟩,
      hd hx⟩
    · rw [ht]; exact Finset.singleton_nonempty _
    · rw [ht]; exact Finset.singleton_subset_iff.mpr hx

private theorem lift_nested {X Y D E : Finset α} {H : Clusters α} (hh : IsHierarchy X H)
    (h : Nested D E) : Nested (liftCluster Y H D) (liftCluster Y H E) := by
  have mono : Monotone (liftCluster Y H) := by
    intro A B hab x hx
    obtain ⟨K, hk, hn, hsub, hx⟩ := mem_lift.mp hx
    exact mem_lift.mpr ⟨K, hk, hn, hsub.trans hab, hx⟩
  rcases h with h | h | h
  · exact Or.inl (mono h)
  · exact Or.inr (Or.inl (mono h))
  · refine Or.inr (Or.inr (Finset.disjoint_left.mpr ?_))
    intro x hx hx'
    obtain ⟨K, hk, ⟨y, hy⟩, hs, hx⟩ := mem_lift.mp hx
    obtain ⟨L, hl, ⟨z, hz⟩, ht, hx'⟩ := mem_lift.mp hx'
    rcases hh.2.2.2 K hk L hl with hkl | hlk | hd
    · exact Finset.disjoint_left.mp h (hs hy) (ht (Finset.inter_subset_inter_right hkl hy))
    · exact Finset.disjoint_left.mp h (hs (Finset.inter_subset_inter_right hlk hz)) (ht hz)
    · exact Finset.disjoint_left.mp hd hx hx'

private theorem nested_lift {X Y D K : Finset α} {H : Clusters α} (hh : IsHierarchy X H)
    (hk : K ∈ H) (hc : Nested (K ∩ Y) D) : Nested K (liftCluster Y H D) := by
  classical
  by_cases hsub : K ⊆ liftCluster Y H D
  · exact Or.inl hsub
  by_cases hdis : Disjoint K (liftCluster Y H D)
  · exact Or.inr (Or.inr hdis)
  obtain ⟨x, hx, hx'⟩ := Finset.not_disjoint_iff.mp hdis
  obtain ⟨L, hl, ⟨y, hy⟩, hld, hxl⟩ := mem_lift.mp hx'
  have contained : ∀ A ∈ H, (A ∩ Y).Nonempty → A ∩ Y ⊆ D → ¬ K ⊆ A := by
    intro A ha hn hd hka
    exact hsub fun z hz => mem_lift.mpr ⟨A, ha, hn, hd, hka hz⟩
  have hlk : L ⊆ K := by
    rcases hh.2.2.2 K hk L hl with h | h | h
    · exact (contained L hl ⟨y, hy⟩ hld h).elim
    · exact h
    · exact (Finset.disjoint_left.mp h hx hxl).elim
  have hyk : y ∈ K ∩ Y := Finset.inter_subset_inter_right hlk hy
  have hdk : D ⊆ K ∩ Y := by
    rcases hc with h | h | h
    · exact (contained K hk ⟨y, hyk⟩ h le_rfl).elim
    · exact h
    · exact (Finset.disjoint_left.mp h hyk (hld hy)).elim
  refine Or.inr (Or.inl ?_)
  intro z hz
  obtain ⟨A, ha, ⟨w, hw⟩, had, hz⟩ := mem_lift.mp hz
  rcases hh.2.2.2 K hk A ha with h | h | h
  · exact (contained A ha ⟨w, hw⟩ had h).elim
  · exact h hz
  · exact (Finset.disjoint_left.mp h (Finset.mem_inter.mp (hdk (had hw))).1
      (Finset.mem_inter.mp hw).1).elim

/-- Extend a hierarchy whose restriction is contained in `G`, adding at most one cluster for
 each previously missing cluster of `G`. -/
private theorem extend {X Y : Finset α} {H G : Clusters α} (hh : IsHierarchy X H)
    (hg : IsHierarchy Y G) (hy : Y ⊆ X) (hsub : prune Y H ⊆ G) :
    ∃ E, IsHierarchy X E ∧ prune Y E = G ∧ H ⊆ E ∧ (E \ H).card ≤ (G \ prune Y H).card := by
  classical
  let M := G \ prune Y H
  let L := M.image (liftCluster Y H)
  let E := H ∪ L
  have memL {K} (hk : K ∈ L) : ∃ D ∈ M, liftCluster Y H D = K := Finset.mem_image.mp hk
  have hd {D} (h : D ∈ M) := (Finset.mem_sdiff.mp h).1
  have trace {D} (h : D ∈ M) := lift_trace hh hy (hg.2.1 D (hd h)).2
  have eh : IsHierarchy X E := by
    refine ⟨Finset.mem_union_left _ hh.1, ?_,
      fun x hx => Finset.mem_union_left _ (hh.2.2.1 x hx), ?_⟩
    · intro K hk
      rcases Finset.mem_union.mp hk with hk | hk
      · exact hh.2.1 _ hk
      obtain ⟨D, hD, rfl⟩ := memL hk
      obtain ⟨x, hx⟩ := (hg.2.1 D (hd hD)).1
      refine ⟨⟨x, Finset.inter_subset_left (trace hD ▸ hx)⟩, ?_⟩
      intro z hz
      obtain ⟨A, ha, _, _, hz⟩ := mem_lift.mp hz
      exact (hh.2.1 A ha).2 hz
    · have mixed {K D} (hk : K ∈ H) (hD : D ∈ M) : Nested K (liftCluster Y H D) := by
        apply nested_lift hh hk
        by_cases hn : (K ∩ Y).Nonempty
        · exact hg.2.2.2 _ (hsub (trace_mem hk hn)) D (hd hD)
        · exact Or.inl (Finset.not_nonempty_iff_eq_empty.mp hn ▸ Finset.empty_subset _)
      intro A ha B hb
      rcases Finset.mem_union.mp ha with ha | ha <;> rcases Finset.mem_union.mp hb with hb | hb
      · exact hh.2.2.2 A ha B hb
      · obtain ⟨D, hD, rfl⟩ := memL hb; exact mixed ha hD
      · obtain ⟨D, hD, rfl⟩ := memL ha; exact nested_symm (mixed hb hD)
      · obtain ⟨D, hD, rfl⟩ := memL ha
        obtain ⟨D', hD', rfl⟩ := memL hb
        exact lift_nested hh (hg.2.2.2 _ (hd hD) _ (hd hD'))
  refine ⟨E, eh, ?_, Finset.subset_union_left, ?_⟩
  · ext D
    constructor
    · intro h
      obtain ⟨hn, K, hk, rfl⟩ := mem_prune.mp h
      rcases Finset.mem_union.mp hk with hk | hk
      · exact hsub (trace_mem hk hn)
      · obtain ⟨D, hD, rfl⟩ := memL hk
        rw [trace hD]; exact hd hD
    · intro hD
      refine mem_prune.mpr ⟨(hg.2.1 _ hD).1, ?_⟩
      by_cases h : D ∈ prune Y H
      · obtain ⟨_, K, hk, hkd⟩ := mem_prune.mp h
        exact ⟨K, Finset.mem_union_left _ hk, hkd⟩
      · have h : D ∈ M := Finset.mem_sdiff.mpr ⟨hD, h⟩
        exact ⟨_, Finset.mem_union_right H (Finset.mem_image_of_mem _ h), trace h⟩
  · apply le_trans (Finset.card_le_card (t := L) ?_) Finset.card_image_le
    intro A ha
    exact (Finset.mem_union.mp (Finset.mem_sdiff.mp ha).1).resolve_left (Finset.mem_sdiff.mp ha).2

private theorem prune_binary {X Y : Finset α} {S : Clusters α} (hs : IsBinaryHierarchy X S)
    (hy : Y ⊆ X) (hn : Y.Nonempty) : IsBinaryHierarchy Y (prune Y S) := by
  have sh := IsBinaryHierarchy.isHierarchy hs
  have ph := prune_hierarchy sh hy hn
  obtain ⟨G, hg, hpg⟩ := exists_isBinaryHierarchy_superset hn ph.2.1 ph.2.2.2
  obtain ⟨E, he, hpr, hse, _⟩ := extend sh (IsBinaryHierarchy.isHierarchy hg) hy hpg
  have heq := binary_max hs he hse
  rw [← heq] at hpr
  rwa [hpr]

private theorem conflict_input_eq {X Y : Finset α} {S G : Clusters α} (hs : IsBinaryHierarchy X S)
    (hg : IsHierarchy Y G) (hy : Y ⊆ X) : conflictingInput Y S G = G \ prune Y S := by
  classical
  have hp := prune_binary hs hy (hg.2.1 _ hg.1).1
  ext D
  simp only [conflictingInput, Finset.mem_filter, Finset.mem_sdiff]
  refine and_congr_right fun hD => ⟨?_, ?_⟩
  · rintro ⟨K, hk, hc⟩ hd
    by_cases hn : (K ∩ Y).Nonempty
    · exact hc (hp.2.2.2.1 _ (trace_mem hk hn) D hd)
    · exact hc (Or.inl (Finset.not_nonempty_iff_eq_empty.mp hn ▸ Finset.empty_subset _))
  · intro hn
    by_contra! hall
    apply hn
    apply mem_binary hp (hg.2.1 D hD).1 (hg.2.1 D hD).2
    intro A ha
    obtain ⟨_, K, hk, rfl⟩ := mem_prune.mp ha
    exact nested_symm (hall K hk)

private theorem rf_card (S E : Clusters α) : (S ∆ E).card = (S \ E).card + (E \ S).card := by
  rw [Finset.symmDiff_def, Finset.card_union_of_disjoint]
  exact Finset.disjoint_left.mpr fun _ h h' => (Finset.mem_sdiff.mp h).2 (Finset.mem_sdiff.mp h').1

/-- For a binary supertree on `X` and any input hierarchy on `Y ⊆ X` (taxa other than a
common orienting leaf), pruned RF distance is twice the incompatible input count plus the
number of missing inner edges. `m` is specified by the binary cluster count on `Y`.

Sources: A. Kupczok, *Split-based computation of majority-rule supertrees*, Methods,
note following Theorem 1, https://doi.org/10.1186/1471-2148-11-205. -/
theorem prune_distance_of_deficit {X Y : Finset α} {S G : Finset (Finset α)}
    (hs : IsBinaryHierarchy X S) (hg : IsHierarchy Y G) (hy : Y ⊆ X) {m : ℕ}
    (hm : G.card + m + 1 = 2 * Y.card) :
    (prune Y S ∆ G).card = 2 * (conflictingInput Y S G).card + m := by
  have hp := prune_binary hs hy (hg.2.1 _ hg.1).1
  have hcard := IsBinaryHierarchy.card_add_one hp
  have h₁ := Finset.card_sdiff_add_card_inter (prune Y S) G
  have h₂ := Finset.card_sdiff_add_card_inter G (prune Y S)
  rw [Finset.inter_comm G] at h₂
  rw [rf_card, conflict_input_eq hs hg hy]
  omega

private def kept (Y : Finset α) (S G : Clusters α) :=
  S.filter fun K => K ∩ Y = ∅ ∨ K ∩ Y ∈ G

private theorem kept_hierarchy {X Y : Finset α} {S G : Clusters α} (hs : IsHierarchy X S)
    (hg : IsHierarchy Y G) (hy : Y ⊆ X) : IsHierarchy X (kept Y S G) := by
  refine ⟨Finset.mem_filter.mpr ⟨hs.1, Or.inr (by rw [Finset.inter_eq_right.mpr hy]; exact hg.1)⟩,
    fun K hk => hs.2.1 _ (Finset.mem_filter.mp hk).1, ?_, ?_⟩
  · intro x hx
    refine Finset.mem_filter.mpr ⟨hs.2.2.1 x hx, ?_⟩
    by_cases h : x ∈ Y
    · right
      rw [Finset.inter_eq_left.mpr (Finset.singleton_subset_iff.mpr h)]
      exact hg.2.2.1 x h
    · exact Or.inl (by ext; simp_all)
  · exact fun K hk L hl => hs.2.2.2 K (Finset.mem_filter.mp hk).1 L (Finset.mem_filter.mp hl).1

private theorem prune_kept (Y : Finset α) (S G : Clusters α) :
    prune Y (kept Y S G) = prune Y S ∩ G := by
  ext D
  constructor
  · intro h
    obtain ⟨hn, K, hk, rfl⟩ := mem_prune.mp h
    obtain ⟨hs, h⟩ := Finset.mem_filter.mp hk
    exact Finset.mem_inter.mpr ⟨trace_mem hs hn, h.resolve_left hn.ne_empty⟩
  · intro h
    obtain ⟨hp, hg⟩ := Finset.mem_inter.mp h
    obtain ⟨hn, K, hk, rfl⟩ := mem_prune.mp hp
    exact mem_prune.mpr ⟨hn, K, Finset.mem_filter.mpr ⟨hk, Or.inr hg⟩, rfl⟩

private theorem conflict_super_eq {Y : Finset α} {S G : Clusters α} (hg : IsBinaryHierarchy Y G) :
    conflictingSuper Y S G = S \ kept Y S G := by
  classical
  ext K
  simp only [conflictingSuper, Finset.mem_filter, Finset.mem_sdiff, kept]
  by_cases hk : K ∈ S
  · simp only [hk, true_and]
    constructor
    · rintro ⟨D, hd, hc⟩ (hem | hm)
      · exact hc (Or.inl (hem ▸ Finset.empty_subset _))
      · exact hc (hg.2.2.2.1 _ hm D hd)
    · intro h
      by_contra! hall
      by_cases hn : (K ∩ Y).Nonempty
      · exact h (Or.inr (mem_binary hg hn Finset.inter_subset_right hall))
      · exact h (Or.inl (Finset.not_nonempty_iff_eq_empty.mp hn))
  · simp [hk]

private theorem prune_mono (Y : Finset α) {S E : Clusters α} (h : S ⊆ E) :
    prune Y S ⊆ prune Y E := by
  intro D hd
  obtain ⟨hn, K, hk, rfl⟩ := mem_prune.mp hd
  exact trace_mem (h hk) hn

private theorem bounds {Y : Finset α} {S G E : Clusters α} (he : prune Y E = G) :
    (S \ kept Y S G).card ≤ (S \ E).card ∧ (G \ prune Y S).card ≤ (E \ S).card := by
  constructor
  · apply Finset.card_le_card
    intro K hk
    obtain ⟨hks, hbad⟩ := Finset.mem_sdiff.mp hk
    refine Finset.mem_sdiff.mpr ⟨hks, fun hke => hbad (Finset.mem_filter.mpr ⟨hks, ?_⟩)⟩
    by_cases hn : (K ∩ Y).Nonempty
    · exact Or.inr (he ▸ trace_mem hke hn)
    · exact Or.inl (Finset.not_nonempty_iff_eq_empty.mp hn)
  · apply Finset.card_le_card_of_surjOn (· ∩ Y)
    intro D hd
    obtain ⟨hdg, hds⟩ := Finset.mem_sdiff.mp hd
    obtain ⟨hn, K, hke, rfl⟩ := mem_prune.mp (he ▸ hdg)
    exact ⟨K, Finset.mem_sdiff.mpr ⟨hke, fun hks => hds (trace_mem hks hn)⟩, rfl⟩

/-- RF distances from `S` to extensions on `X` pruning exactly to the input `G` on `Y`.
With `binary = true` only binary extensions (edge grafts) are admitted; with `false` all
hierarchies (edge or node grafts) are admitted. Taxon sets omit the common orienting leaf.
`true` models Kupczok’s `d⁺` only for binary inputs: it does not resolve input multifurcations.

Sources: A. Kupczok, *Split-based computation of majority-rule supertrees*, Methods,
“Distance computations for MR supertrees”, https://doi.org/10.1186/1471-2148-11-205. -/
def graftDistances (binary : Bool) (X Y : Finset α) (S G : Finset (Finset α)) : Set ℕ :=
  {d | ∃ E, (if binary then IsBinaryHierarchy X E else IsHierarchy X E) ∧
    prune Y E = G ∧ (S ∆ E).card = d}

/-- For binary supertree and input hierarchies on `X` and `Y ⊆ X`, both oriented away from the
same extra leaf, let `B` and `C` count respectively supertree and input splits involved in an
incompatibility. Then `C ≤ B`, the pruned RF distance is `2C`, the least RF distance over all
extensions is `B + C`, and the least over binary extensions is `2B`. Both minima are attained.

Sources: A. Kupczok, *Split-based computation of majority-rule supertrees*, Methods,
Theorems 1–3, https://doi.org/10.1186/1471-2148-11-205. -/
theorem split_incompatibility_distances {X Y : Finset α} {S G : Finset (Finset α)}
    (hs : IsBinaryHierarchy X S) (hg : IsBinaryHierarchy Y G) (hy : Y ⊆ X) :
    let B := (conflictingSuper Y S G).card
    let C := (conflictingInput Y S G).card
    C ≤ B ∧ (prune Y S ∆ G).card = 2 * C ∧ IsLeast (graftDistances false X Y S G) (B + C) ∧
      IsLeast (graftDistances true X Y S G) (2 * B) := by
  classical
  dsimp only
  have sh := IsBinaryHierarchy.isHierarchy hs
  have gh := IsBinaryHierarchy.isHierarchy hg
  have hminus := prune_distance_of_deficit hs gh hy (m := 0) (by
    simpa using IsBinaryHierarchy.card_add_one hg)
  rw [conflict_input_eq hs gh hy] at hminus ⊢
  rw [conflict_super_eq hg]
  let H := kept Y S G
  have hp : prune Y H = prune Y S ∩ G := prune_kept Y S G
  obtain ⟨E, he, heG, hHE, hadded⟩ := extend (kept_hierarchy sh gh hy) gh hy
    (hp ▸ Finset.inter_subset_right)
  have missing : G \ prune Y H = G \ prune Y S := by
    rw [hp]
    ext
    simp
  rw [missing] at hadded
  have hHS : H ⊆ S := Finset.filter_subset _ _
  have leftLe {T : Clusters α} (hHT : H ⊆ T) : (S \ T).card ≤ (S \ H).card :=
    Finset.card_le_card fun _ h => Finset.mem_sdiff.mpr
      ⟨(Finset.mem_sdiff.mp h).1, fun hh => (Finset.mem_sdiff.mp h).2 (hHT hh)⟩
  have rightLe : (E \ S).card ≤ (E \ H).card :=
    Finset.card_le_card fun _ h => Finset.mem_sdiff.mpr
      ⟨(Finset.mem_sdiff.mp h).1, fun hh => (Finset.mem_sdiff.mp h).2 (hHS hh)⟩
  obtain ⟨T, ht, hET⟩ := exists_isBinaryHierarchy_superset (sh.2.1 X sh.1).1 he.2.1 he.2.2.2
  have htG : prune Y T = G :=
    (binary_max hg (prune_hierarchy (IsBinaryHierarchy.isHierarchy ht) hy (gh.2.1 _ gh.1).1)
      (heG ▸ prune_mono Y hET)).symm
  have balance {U : Clusters α} (hu : IsBinaryHierarchy X U) : (S \ U).card = (U \ S).card :=
    Finset.card_sdiff_comm (by
      have := IsBinaryHierarchy.card_add_one hs
      have := IsBinaryHierarchy.card_add_one hu
      omega)
  have lbE := bounds (S := S) heG
  have lbT := bounds (S := S) htG
  have el : (S \ E).card = (S \ H).card := le_antisymm (leftLe hHE) lbE.1
  have er : (E \ S).card = (G \ prune Y S).card := le_antisymm (rightLe.trans hadded) lbE.2
  have tl : (S \ T).card = (S \ H).card := le_antisymm (leftLe (hHE.trans hET)) lbT.1
  refine ⟨lbT.2.trans (by rw [← balance ht, tl]), by simpa using hminus, ⟨?_, ?_⟩, ⟨?_, ?_⟩⟩
  · exact ⟨E, he, heG, by rw [rf_card, el, er]⟩
  · rintro d ⟨U, _, huG, rfl⟩
    rw [rf_card]; exact Nat.add_le_add (bounds (S := S) huG).1 (bounds (S := S) huG).2
  · exact ⟨T, ht, htG, by rw [rf_card, ← balance ht, tl, two_mul]⟩
  · rintro d ⟨U, hu, huG, rfl⟩
    rw [rf_card, ← balance hu, two_mul]
    exact Nat.add_le_add (bounds (S := S) huG).1 (bounds (S := S) huG).1

/-- For binary trees with identical taxon sets `X` (apart from the same orienting leaf), pruning
changes nothing and the least RF distance in either grafting convention is the usual RF distance.
Thus summing over such inputs gives the same RF objective in all three cases.

Sources: A. Kupczok, *Split-based computation of majority-rule supertrees*, Results,
“Score computation”, https://doi.org/10.1186/1471-2148-11-205. -/
theorem equal_taxa_distances {X : Finset α} {S G : Finset (Finset α)}
    (hs : IsBinaryHierarchy X S) (hg : IsBinaryHierarchy X G) :
    prune X S = S ∧ ∀ b, IsLeast (graftDistances b X X S G) (S ∆ G).card := by
  have idOn {H : Clusters α} (hh : IsHierarchy X H) : prune X H = H := by
    ext K
    constructor
    · intro hk
      obtain ⟨_, A, ha, rfl⟩ := mem_prune.mp hk
      rwa [Finset.inter_eq_left.mpr (hh.2.1 A ha).2]
    · intro hk
      exact mem_prune.mpr ⟨(hh.2.1 _ hk).1, K, hk, Finset.inter_eq_left.mpr (hh.2.1 _ hk).2⟩
  refine ⟨idOn (IsBinaryHierarchy.isHierarchy hs), fun b => ⟨?_, ?_⟩⟩
  · exact ⟨G, by cases b <;> simp [hg, IsBinaryHierarchy.isHierarchy hg],
      idOn (IsBinaryHierarchy.isHierarchy hg), rfl⟩
  · rintro d ⟨E, hE, heG, rfl⟩
    have hh : IsHierarchy X E := by
      cases b
      · exact hE
      · exact IsBinaryHierarchy.isHierarchy hE
    rw [idOn hh] at heG
    rw [heG]

/-- On a finite indexed profile of binary inputs and binary supertree views, with `Y i ⊆ X i`
for every input in `I`, summing the pruned RF distances, the node-or-edge minima, and the
edge-only minima gives the sums of `2C`, `B + C`, and `2B`, respectively. Each pair may use
its own common orienting taxon; an input occurring at two indices contributes twice.

Sources: A. Kupczok, *Split-based computation of majority-rule supertrees*, Results,
“Score computation”, and Methods, Theorems 1–3, https://doi.org/10.1186/1471-2148-11-205. -/
theorem profile_scores {ι : Type*} (I : Finset ι) (X Y : ι → Finset α)
    (S G : ι → Finset (Finset α)) (hs : ∀ i ∈ I, IsBinaryHierarchy (X i) (S i))
    (hg : ∀ i ∈ I, IsBinaryHierarchy (Y i) (G i)) (hy : ∀ i ∈ I, Y i ⊆ X i) :
    let B := fun i => (conflictingSuper (Y i) (S i) (G i)).card
    let C := fun i => (conflictingInput (Y i) (S i) (G i)).card
    (∑ i ∈ I, (prune (Y i) (S i) ∆ G i).card) = ∑ i ∈ I, 2 * C i ∧
    (∑ i ∈ I, sInf (graftDistances false (X i) (Y i) (S i) (G i))) = ∑ i ∈ I, (B i + C i) ∧
    (∑ i ∈ I, sInf (graftDistances true (X i) (Y i) (S i) (G i))) = ∑ i ∈ I, 2 * B i := by
  have h i (hi : i ∈ I) := split_incompatibility_distances (hs i hi) (hg i hi) (hy i hi)
  exact ⟨Finset.sum_congr rfl fun i hi => (h i hi).2.1,
    Finset.sum_congr rfl fun i hi => (h i hi).2.2.1.csInf_eq,
    Finset.sum_congr rfl fun i hi => (h i hi).2.2.2.csInf_eq⟩

end Biology.Phylogenetics.Supertree
