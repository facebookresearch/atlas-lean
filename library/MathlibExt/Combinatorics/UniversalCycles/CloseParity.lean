/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Combinatorics.UniversalCycles.LowLayerRead

/-!
# Covering exactly the unpaired part, on the actual remaining low-layer host
-/

namespace MathlibExt.Combinatorics.UniversalCycles

/-- **A zero-or-one unmatched part in the prepared host.** At most one exterior
vertex is missing from the image of the represented tags. Suppose the low-layer host
on $n$ letters has vertex degrees divisible by $r+1$, $r\ge2$, and fixed sufficiently
small missing $r$-degree. For any later budget $n/t$ and sufficiently large $n$,
all unrepresented exterior edges together with some wholly inner edges partition into
tight double cycles. The wholly inner payment meets a prescribed pool of size at least
$n/a$ and has maximum $r$-degree at most $n/t$. No represented cone is consumed.

Source: [S. Glock, F. Joos, D. Kühn and D. Osthus, *Euler tours in hypergraphs*
(arXiv:1808.07720v2, §1.2, Theorem 2, p. 2, target tour problem; here: tight cycles; handling the
parity remainder)][glockJoosKuhnOsthus2020]. -/
public theorem close_parity_remainder (r a : ℕ) (hr : 2 ≤ r) (ha : 0 < a) :
    ∃ d : ℕ, 0 < d ∧ ∀ t > 0, ∃ N : ℕ, ∀ n ≥ N, ∀ (I : Type) [Fintype I] (x : I ↪ Fin n)
      (U Y : Finset (Fin n)) (H : Finset (Finset (Fin n))), Y ⊆ U → n ≤ a * Y.card →
      (∀ i, x i ∉ U) → ((Finset.univ \ U) \ Finset.univ.image x).card ≤ 1 →
      (∀ z, r + 1 ∣ (H.filter (z ∈ ·)).card) → let low := lowerLayers Finset.univ U (r+1) 1
      H ⊆ low → (∀ s : Finset (Fin n), s.card = r → ((low \ H).filter (s ⊆ ·)).card ≤ n/d) →
      let inner := U.powersetCard (r+1)
      let represented := ownedCones x Finset.univ (fun i ↦ vertexLink H (x i))
      ∃ Z ⊆ H, ∃ E ⊆ inner ∩ H, HasCyclePartition (r+1) (Z ∪ E) ∧ Disjoint Z (represented ∪ inner) ∧
        H ⊆ inner ∪ (represented ∪ Z) ∧ (∀ e ∈ E, (e ∩ Y).Nonempty) ∧
        ∀ s : Finset (Fin n), s.card = r → (E.filter (s ⊆ ·)).card ≤ n/t := by
  classical
  obtain ⟨d,dp,solve⟩ := unmatched_vertex_cover r a hr ha
  refine ⟨d,dp,fun t ht ↦ ?_⟩; obtain ⟨N,go⟩ := solve t ht; refine ⟨N,?_⟩
  intro n big I fi x U Y H yu room outside singles deg low sub holes inner represented
  let X := (Finset.univ \ U) \ Finset.univ.image x
  let Z := H.filter fun e ↦ (e ∩ X).Nonempty
  have high {e} (he : e ∈ H) := (Finset.mem_filter.mp (sub he)).2
  have apart : Disjoint Z (represented ∪ inner) := by
    apply Finset.disjoint_left.mpr; intro e ez used
    obtain ⟨eh,y,hit⟩ := Finset.mem_filter.mp ez
    obtain ⟨ye,yX⟩ := Finset.mem_inter.mp hit; obtain ⟨yx,nrep⟩ := Finset.mem_sdiff.mp yX
    have yout := (Finset.mem_sdiff.mp yx).2
    rcases Finset.mem_union.mp used with pair | h
    · obtain ⟨_,i,xe⟩ := owned_live_cones.mp pair
      have same := Finset.card_le_one.mp (high eh) _ (Finset.mem_sdiff.mpr ⟨ye,yout⟩) _
        (Finset.mem_sdiff.mpr ⟨xe,outside i⟩)
      exact nrep (same.symm ▸ Finset.mem_image_of_mem x (Finset.mem_univ i))
    · exact yout ((Finset.mem_powersetCard.mp h).1 ye)
  have covers : H ⊆ inner ∪ (represented ∪ Z) := by
    intro e eh; by_cases inside : e ⊆ U
    · exact Finset.mem_union_left _ (Finset.mem_powersetCard.mpr ⟨inside,
        (Finset.mem_powersetCard.mp (Finset.mem_filter.mp (sub eh)).1).2⟩)
    obtain ⟨y,ye,ys⟩ := Finset.not_subset.mp inside; apply Finset.mem_union_right
    by_cases tag : y ∈ Finset.univ.image x
    · obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp tag
      exact Finset.mem_union_left _ (owned_live_cones.mpr ⟨eh,i,ye⟩)
    · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨eh,y,Finset.mem_inter.mpr
        ⟨ye,Finset.mem_sdiff.mpr ⟨Finset.mem_sdiff.mpr ⟨Finset.mem_univ _,ys⟩,tag⟩⟩⟩)
  refine ⟨Z,Finset.filter_subset ..,?_⟩
  by_cases non : X.Nonempty
  · obtain ⟨v,hv⟩ := non
    have only : X = {v} := Finset.eq_singleton_iff_unique_mem.mpr ⟨hv,fun y hy ↦
      Finset.card_le_one.mp singles _ hy _ hv⟩
    have outside' := (Finset.mem_sdiff.mp (Finset.mem_sdiff.mp hv).1).2
    obtain ⟨loc,sz,miss⟩ := low_link_facts (by omega : 0 < r) U v outside' H sub holes
    have core : inner ⊆ low := fun e he ↦ Finset.mem_filter.mpr ⟨Finset.mem_powersetCard.mpr
      ⟨Finset.subset_univ _,(Finset.mem_powersetCard.mp he).2⟩,by
      rw [Finset.sdiff_eq_empty_iff_subset.mpr (Finset.mem_powersetCard.mp he).1]; simp⟩
    have loss : inner \ (inner ∩ H) ⊆ low \ H := by
      intro e he; obtain ⟨ei,absent⟩ := Finset.mem_sdiff.mp he
      exact Finset.mem_sdiff.mpr ⟨core ei,fun h ↦ absent (Finset.mem_inter.mpr ⟨ei,h⟩)⟩
    obtain ⟨E,ok,safe,part,paid⟩ := go n big U Y v (vertexLink H v) (inner ∩ H) yu room outside'
      loc (sz.symm ▸ deg v) miss Finset.inter_subset_left (fun s hs ↦ (Finset.card_le_card
        (Finset.filter_subset_filter _ loss)).trans (holes s hs))
    have eq : Z = (vertexLink H v).image (insert v) := by
      ext e; constructor
      · intro h; obtain ⟨eh,y,hit⟩ := Finset.mem_filter.mp h
        have yv := Finset.mem_singleton.mp (only ▸ (Finset.mem_inter.mp hit).2)
        have ve := yv ▸ (Finset.mem_inter.mp hit).1
        exact Finset.mem_image.mpr ⟨e.erase v,mem_vertexLink.mpr ⟨Finset.notMem_erase _ _,by
          rwa [Finset.insert_erase ve]⟩,Finset.insert_erase ve⟩
      · intro h; obtain ⟨f,hf,rfl⟩ := Finset.mem_image.mp h
        exact Finset.mem_filter.mpr ⟨(mem_vertexLink.mp hf).2,v,Finset.mem_inter.mpr
          ⟨Finset.mem_insert_self ..,hv⟩⟩
    exact ⟨E,ok,eq.symm ▸ part,apart,covers,safe,paid⟩
  · have empty : Z = ∅ := Finset.filter_eq_empty_iff.mpr fun _ _ h ↦ non
      (h.mono Finset.inter_subset_right)
    exact ⟨∅,Finset.empty_subset _,by rw [empty,Finset.union_empty]; exact ⟨∅,by simp,by simp⟩,
      apart,covers,by simp,by simp⟩

end MathlibExt.Combinatorics.UniversalCycles
