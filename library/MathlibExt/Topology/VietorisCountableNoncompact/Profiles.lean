/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Topology.VietorisCountableNoncompact.Escape
public import Mathlib.Topology.Compactness.SigmaCompact
import Mathlib.Order.WellFounded
import Mathlib.Data.Set.Card

/-!
# Containment tests on noncompact subgroups

On a compact family, inclusion is well-founded and a countable list of containment tests
has only countably many outcomes. In the other direction, countably many open sets detecting
all proper closed subgroups of each member suffice to count the family itself.
-/

open Filter Set Topology
open MathlibExt.Topology.VietorisSigmaCompactNoncompactSubgroupsKourovka8Problem63Wanted

namespace VietorisSubgroups

attribute [local instance] vietorisTopology

variable {G : Type} [TopologicalSpace G] [Group G] [IsTopologicalGroup G]
  [LocallyCompactSpace G] [T2Space G] {E : Set (Space G)}

/-- A sequence in a compact family of noncompact subgroups has a cluster subgroup
which contains terms of the sequence in each of its neighborhoods. -/
public theorem exists_cluster_above (hE : IsCompact E)
    (hn : ∀ K ∈ E, ¬ IsCompact (K.1 : Set G)) (f : ℕ → Space G) (hf : ∀ i, f i ∈ E) :
    ∃ J ∈ E, ∀ U ∈ 𝓝 J, ∃ᶠ i in atTop, f i ∈ U ∧ (f i).1 ≤ J.1 := by
  obtain ⟨J, hj, hc⟩ := hE.exists_clusterPt (f := map f atTop)
    (tendsto_principal.mpr (Eventually.of_forall hf))
  obtain ⟨C, hC, hJC, hsep⟩ := exists_compact_separator hE hn J
  refine ⟨J, hj, fun U hU ↦ ?_⟩
  have h := mapClusterPt_iff_frequently.mp (show MapClusterPt J atTop f from hc)
    _ (inter_mem hU ((isOpen_upper hC.isClosed.isOpen_compl).mem_nhds hJC))
  exact h.mono fun i hi ↦ ⟨hi.1, hsep _ (hf i) hi.2⟩

private theorem countable_on_compact (hE : IsCompact E)
    (hn : ∀ K ∈ E, ¬ IsCompact (K.1 : Set G)) (B : ℕ → Space G) :
    ((fun K : Space G ↦ {i | K.1 ≤ (B i).1}) '' E).Countable := by
  classical
  let P := fun K : Space G ↦ {i | K.1 ≤ (B i).1}
  -- A finite part of the positive answers forces all the positive answers.
  have key (H : Space G) : ∃ n : ℕ, ∀ K ∈ E, P H ∩ Iio n ⊆ P K → P H ⊆ P K := by
    by_contra! h
    choose f hf hpre hfail using h
    obtain ⟨J, -, hj⟩ := exists_cluster_above hE hn f hf
    have hJ : P H ⊆ P J := by
      intro i hi
      by_contra hnJ
      obtain ⟨j, hij, hj', -⟩ := frequently_atTop'.mp (hj _
        ((isClosed_upper (B i).2).isOpen_compl.mem_nhds hnJ)) i
      exact hj' (hpre j ⟨hi, hij⟩)
    obtain ⟨j, -, hle⟩ := (hj _ univ_mem).exists
    exact hfail j fun i hi ↦ hle.trans (hJ hi)
  let force := fun s : Finset ℕ ↦ {i | ∀ K ∈ E, (s : Set ℕ) ⊆ P K → i ∈ P K}
  apply (countable_range force).mono
  rintro _ ⟨H, hH, rfl⟩
  obtain ⟨n, h⟩ := key H
  let s := (Finset.range n).filter (· ∈ P H)
  have hs : (s : Set ℕ) = P H ∩ Iio n := by ext; simp [s, and_comm]
  refine ⟨s, Set.ext fun i ↦ ⟨fun hi ↦ hi H hH (hs ▸ inter_subset_left), ?_⟩⟩
  exact fun hi K hK hk ↦ h K hK (by rwa [hs] at hk) hi

/-- A countable list of closed subgroups gives only countably many patterns of containment
among the noncompact closed subgroups if the Vietoris space is σ-compact. -/
public theorem countable_profiles [SigmaCompactSpace (Space G)] (B : ℕ → Space G) :
    ((fun K : Space G ↦ {i | K.1 ≤ (B i).1}) ''
      {K : Space G | ¬ IsCompact (K.1 : Set G)}).Countable := by
  have h := isSigmaCompact_univ.of_isClosed_subset (isClosed_noncompact G) (subset_univ _)
  obtain ⟨E, hc, he⟩ := h
  rw [← he, image_iUnion]
  apply countable_iUnion
  intro i
  apply countable_on_compact (hc i) _ B
  intro K hK
  have : K ∈ ⋃ j, E j := mem_iUnion.mpr ⟨i, hK⟩
  rwa [he] at this

private theorem wellFounded_inclusion (hE : IsCompact E)
    (hn : ∀ K ∈ E, ¬ IsCompact (K.1 : Set G)) :
    WellFounded (fun K H : E ↦ K.val.1 < H.val.1) := by
  rw [wellFounded_iff_isEmpty_descending_chain]
  refine ⟨fun ⟨f, hf⟩ ↦ ?_⟩
  have hanti : Antitone (fun i ↦ (f i).val.1) := antitone_nat_of_succ_le fun i ↦ (hf i).le
  obtain ⟨J, -, hj⟩ := exists_cluster_above hE hn (fun i ↦ (f i).val) fun i ↦ (f i).property
  obtain ⟨i, -, hi⟩ := (hj _ univ_mem).exists
  have hnot : ¬ J.1 ≤ (f (i + 1)).val.1 := fun h ↦ (hf i).not_ge (hi.trans h)
  obtain ⟨j, hij, hj', -⟩ := frequently_atTop.mp (hj _
    ((isClosed_upper (f (i + 1)).val.2).isOpen_compl.mem_nhds hnot)) (i + 1)
  exact hj' (hanti hij)

/-- Count a compact family of noncompact closed subgroups by testing proper subgroups.
Different members may use different countable collections of open sets. -/
public theorem countable_of_tests (hE : IsCompact E)
    (hn : ∀ K ∈ E, ¬ IsCompact (K.1 : Set G))
    (ht : ∀ H ∈ E, ∃ T : Set (Set G), T.Countable ∧ (∀ U ∈ T, IsOpen U) ∧
      ∀ K : Space G, K.1 < H.1 → ∃ U ∈ T, (K.1 : Set G) ⊆ Uᶜ ∧ ¬ (H.1 : Set G) ⊆ Uᶜ) :
    E.Countable := by
  let D := fun H : Space G ↦ {K ∈ E | K.1 ≤ H.1}
  have localize {S : Set (Space G)} (hs : IsCompact S) (hse : S ⊆ E)
      (h : ∀ K ∈ S, (D K).Countable) : S.Countable := by
    refine hs.induction_on (p := Set.Countable) countable_empty
      (fun _ _ hst ht ↦ ht.mono hst) (fun _ _ hs ht ↦ hs.union ht) ?_
    intro K hK
    obtain ⟨C, hc, hk, hsep⟩ := exists_compact_separator hE hn K
    refine ⟨D K, ?_, h K hK⟩
    filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds
      ((isOpen_upper hc.isClosed.isOpen_compl).mem_nhds hk)] with L hL hLC
    exact ⟨hse hL, hsep L (hse hL) hLC⟩
  apply localize hE Subset.rfl
  suffices ∀ H : E, (D H.val).Countable from fun H hH ↦ this ⟨H, hH⟩
  intro H
  induction H using (wellFounded_inclusion hE hn).induction with
  | h H ih =>
    obtain ⟨T, hT, ho, htest⟩ := ht H.val H.property
    have hc : IsCompact (D H.val) := hE.inter_right (isClosed_upper H.val.2)
    let S := fun U : Set G ↦ D H.val ∩ {K : Space G | (K.1 : Set G) ⊆ Uᶜ}
    have hs (U) (hu : U ∈ T) (hu' : ¬ (H.val.1 : Set G) ⊆ Uᶜ) : (S U).Countable := by
      apply localize (hc.inter_right (isClosed_upper (ho U hu).isClosed_compl))
        (fun _ h ↦ h.1.1)
      exact fun K hK ↦ ih ⟨K, hK.1.1⟩ (lt_of_le_not_ge hK.1.2 fun hle ↦
        hu' (Subset.trans hle hK.2))
    refine ((hT.biUnion fun U hu ↦ countable_iUnion fun h ↦ hs U hu h).insert H.val).mono ?_
    intro K hK
    rcases hK.2.eq_or_lt with heq | hlt
    · exact Or.inl (Subtype.ext heq)
    obtain ⟨U, hu, hk, hh⟩ := htest K hlt
    exact Or.inr (mem_iUnion₂.mpr ⟨U, hu, mem_iUnion.mpr ⟨hh, hK, hk⟩⟩)

end VietorisSubgroups
