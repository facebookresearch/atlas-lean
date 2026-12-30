/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Combinatorics.UniversalCycles.UnmatchedCover
public import MathlibExt.Combinatorics.UniversalCycles.FixedPairPreparation

/-!
# Interpreting all remaining exterior links in the physical low-layer host
-/

namespace MathlibExt.Combinatorics.UniversalCycles

/-- **An actual low-layer link at any exterior vertex.** In a rank-$(r+1)$ host with
at most one exterior letter per edge, the link at $x\notin U$ is on $U$, its size is
the degree of $x$, and its missing $(r-1)$-degree is bounded by the physical missing
$r$-degree of the low layer, for $r>0$. This applies whether or not $x$ has a partner.

Source: [S. Glock, F. Joos, D. Kühn and D. Osthus, *Euler tours in hypergraphs*
(arXiv:1808.07720v2, §1.2, Theorem 2, p. 2, target tour problem; here: vertex links; low-layer
accounting)][glockJoosKuhnOsthus2020]. -/
public theorem low_link_facts {n r D : ℕ} (hr : 0 < r) (U : Finset (Fin n)) (v : Fin n)
    (out : v ∉ U) (H : Finset (Finset (Fin n))) : let base := lowerLayers Finset.univ U (r+1) 1
    H ⊆ base → (∀ s : Finset (Fin n), s.card = r → ((base \ H).filter (s ⊆ ·)).card ≤ D) →
    let K := vertexLink H v
    K ⊆ U.powersetCard r ∧ K.card = (H.filter (v ∈ ·)).card ∧ ∀ s : Finset (Fin n),
      s.card = r-1 → ((U.powersetCard r \ K).filter (s ⊆ ·)).card ≤ D := by
  classical
  intro base low missing K
  have inside (f) (hf : f ∈ K) : f ∈ U.powersetCard r := by
    obtain ⟨away,hit⟩ := mem_vertexLink.mp hf
    obtain ⟨top,one⟩ := Finset.mem_filter.mp (low hit)
    have rank := (Finset.mem_powersetCard.mp top).2; rw [Finset.card_insert_of_notMem away] at rank
    refine Finset.mem_powersetCard.mpr ⟨fun z hz ↦ ?_,by omega⟩
    by_contra no
    have vv : v ∈ insert v f \ U := Finset.mem_sdiff.mpr ⟨Finset.mem_insert_self ..,out⟩
    have same := Finset.card_le_one.mp one _ vv _
      (Finset.mem_sdiff.mpr ⟨Finset.mem_insert_of_mem hz,no⟩)
    exact away (same.symm ▸ hz)
  have restore : K.image (insert v) = H.filter (v ∈ ·) := by
    ext e; constructor
    · intro h; obtain ⟨f,hf,rfl⟩ := Finset.mem_image.mp h
      exact Finset.mem_filter.mpr ⟨(mem_vertexLink.mp hf).2,Finset.mem_insert_self ..⟩
    · intro he; obtain ⟨eh,ve⟩ := Finset.mem_filter.mp he
      exact Finset.mem_image.mpr ⟨e.erase v,mem_vertexLink.mpr ⟨Finset.notMem_erase _ _,by
        rwa [Finset.insert_erase ve]⟩,Finset.insert_erase ve⟩
  refine ⟨fun _ ↦ inside _,?_,fun s hs ↦ ?_⟩
  · rw [← restore,Finset.card_image_of_injOn]; intro e he f hf eq
    simpa only [Finset.erase_insert (mem_vertexLink.mp he).1,Finset.erase_insert
      (mem_vertexLink.mp hf).1] using congrArg (fun t : Finset (Fin n) ↦ t.erase v) eq
  · by_cases sy : s ⊆ U
    · have rank : (insert v s).card = r := by
        rw [Finset.card_insert_of_notMem (fun h ↦ out (sy h)),hs]; omega
      apply le_trans _ (missing (insert v s) rank); apply Finset.card_le_card_of_injOn (insert v)
      · intro f hf; obtain ⟨gone,inc⟩ := Finset.mem_filter.mp hf
        obtain ⟨fU,no⟩ := Finset.mem_sdiff.mp gone
        obtain ⟨sub,rank⟩ := Finset.mem_powersetCard.mp fU
        have fresh : v ∉ f := fun h ↦ out (sub h)
        have ext : insert v f \ U = {v} := by
          ext z; simp only [Finset.mem_insert,Finset.mem_sdiff,Finset.mem_singleton]
          exact ⟨fun h ↦ h.1.resolve_right (fun zz ↦ h.2 (sub zz)),fun eq ↦ ⟨Or.inl eq,eq ▸ out⟩⟩
        have ok : insert v f ∈ base := Finset.mem_filter.mpr ⟨Finset.mem_powersetCard.mpr
          ⟨Finset.subset_univ _,by rw [Finset.card_insert_of_notMem fresh,rank]⟩,by rw [ext]; simp⟩
        exact Finset.mem_filter.mpr ⟨Finset.mem_sdiff.mpr ⟨ok,fun h ↦ no
          (mem_vertexLink.mpr ⟨fresh,h⟩)⟩,Finset.insert_subset_insert v inc⟩
      · intro e he f hf eq
        have fresh {l} (h : l ∈ (U.powersetCard r \ K).filter (s ⊆ ·)) : v ∉ l := fun zz ↦
          out ((Finset.mem_powersetCard.mp (Finset.mem_sdiff.mp (Finset.mem_filter.mp h).1).1).1 zz)
        simpa only [Finset.erase_insert (fresh he),Finset.erase_insert (fresh hf)] using
          congrArg (fun t : Finset (Fin n) ↦ t.erase v) eq
    · rw [Finset.filter_eq_empty_iff.mpr (fun e he inc ↦ sy (inc.trans
        (Finset.mem_powersetCard.mp (Finset.mem_sdiff.mp he).1).1)),Finset.card_empty]
      exact Nat.zero_le _

/-- **Edges covered by an exterior tag set.** Coning the actual links at the finite
tags $X$ reproduces exactly the host edges meeting those tags. This identity imposes
no restriction on how many tags a single edge contains.

Source: [S. Glock, F. Joos, D. Kühn and D. Osthus, *Euler tours in hypergraphs*
(arXiv:1808.07720v2, §1.2, Theorem 2, p. 2, target tour problem; here: vertex
links)][glockJoosKuhnOsthus2020]. -/
public theorem owned_live_cones {I V : Type*} [DecidableEq V] [Fintype I] {x : I ↪ V}
    {H : Finset (Finset V)} {e : Finset V} :
    e ∈ ownedCones x Finset.univ (fun i ↦ vertexLink H (x i)) ↔ e ∈ H ∧ ∃ i, x i ∈ e := by
  constructor
  · intro h; obtain ⟨i,_,hit⟩ := Finset.mem_biUnion.mp h
    obtain ⟨f,hf,rfl⟩ := Finset.mem_image.mp hit
    exact ⟨(mem_vertexLink.mp hf).2,i,Finset.mem_insert_self ..⟩
  · rintro ⟨eh,i,xi⟩; exact Finset.mem_biUnion.mpr ⟨i,Finset.mem_univ _,Finset.mem_image.mpr
      ⟨e.erase (x i),mem_vertexLink.mpr ⟨Finset.notMem_erase _ _,by rwa [Finset.insert_erase xi]⟩,
        Finset.insert_erase xi⟩⟩

end MathlibExt.Combinatorics.UniversalCycles
