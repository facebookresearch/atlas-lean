/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Combinatorics.UniversalCycles.DepthZero
public import MathlibExt.Combinatorics.UniversalCycles.HighClearing
public import MathlibExt.Combinatorics.UniversalCycles.LinkGridRule

/-!
# Relabeling the physical links after clearing the higher layers
-/

namespace MathlibExt.Combinatorics.UniversalCycles

/-- **Permutation interchanging specified pairs.** For distinct paired tags $x_{i,0},x_{i,1}$
there is an involution interchanging the tags of each pair and fixing all other letters.
This includes empty families and allows an unmatched exterior letter.

Source: [S. Glock, F. Joos, D. Kühn and D. Osthus, *Euler tours in hypergraphs*
(arXiv:1808.07720v2, §1.2, Theorem 2, p. 2, target tour problem; here: vertex links; paired
relabeling)][glockJoosKuhnOsthus2020]. -/
public theorem exterior_pair_involution {I V : Type*} (x : I × Bool ↪ V) : ∃ p : Equiv.Perm V,
    (∀ j, p (x j) = x (j.1,!j.2)) ∧ (∀ v, (∀ j, x j ≠ v) → p v = v) ∧ Function.Involutive p := by
  classical
  let f (v : V) := if h : ∃ j, x j = v then x (h.choose.1,!h.choose.2) else v
  have swap (j : I × Bool) : f (x j) = x (j.1,!j.2) := by
    have yes : ∃ i, x i = x j := ⟨j,rfl⟩
    have same := x.injective yes.choose_spec
    simp only [f, dite_eq_left yes, same]
  have stay (v) (out : ∀ j, x j ≠ v) : f v = v := dite_eq_right (by simpa using out)
  have inv (v : V) : f (f v) = v := by
    by_cases h : ∃ j, x j = v
    · obtain ⟨⟨i,z⟩,rfl⟩ := h; rw [swap,swap]; cases z <;> rfl
    · have h' := stay v (fun j eq ↦ h ⟨j,eq⟩); rw [h',h']
  exact ⟨⟨f,f,inv,inv⟩,swap,stay,inv⟩

/-- **Initial equalization hypotheses from physical low-layer holes.** In a uniform host
with at most one exterior letter per edge, take disjoint pairs of physical exterior centers.
Each link size equals the degree of its center and all its faces are inner. If the missing
physical low-layer maximum $r$-degree is $D$, then the missing common links, all coned at
the first member of each pair, have maximum $r$-degree at most $2D$. No relation between
the two missing-link patterns is assumed. This allows any unmatched exterior vertex.

Source: [S. Glock, F. Joos, D. Kühn and D. Osthus, *Euler tours in hypergraphs*
(arXiv:1808.07720v2, §1.2, Theorem 2, p. 2, target tour problem; here: link reduction;
physical-to-common relabeling)][glockJoosKuhnOsthus2020]. -/
public theorem common_defect_after_clearing {I : Type*} [Fintype I] {n r d : ℕ} (U : Finset (Fin n))
    (x : I × Bool ↪ Fin n) (out : ∀ j, x j ∉ U) (G : Finset (Finset (Fin n))) :
    let base := lowerLayers Finset.univ U (r + 1) 1
    let H := fun i z ↦ vertexLink G (x (i,z))
    G ⊆ base → (∀ s : Finset (Fin n), s.card = r → ((base \ G).filter (s ⊆ ·)).card ≤ d) →
      (∀ i z, H i z ⊆ U.powersetCard r ∧ (H i z).card = (G.filter (x (i,z) ∈ ·)).card) ∧
      ∀ s : Finset (Fin n), s.card = r → ((Finset.univ.biUnion fun i ↦
        (U.powersetCard r \ (H i false ∩ H i true)).image
          (insert (x (i,false)))).filter (s ⊆ ·)).card ≤ 2 * d := by
  classical
  intro base H host missing
  obtain ⟨p,swap,fix,_⟩ := exterior_pair_involution x
  have stays {e : Finset (Fin n)} (eu : e ⊆ U) : e.image p = e := by
    calc
      _ = e.image id := Finset.image_congr fun v hv ↦ fix v fun j eq ↦ out j (eq.symm ▸ eu hv)
      _ = _ := Finset.image_id
  have legit (j : I × Bool) (e : Finset (Fin n)) (he : e ∈ U.powersetCard r) :
      insert (x j) e ∈ base := by
    obtain ⟨sub,rank⟩ := Finset.mem_powersetCard.mp he
    refine Finset.mem_filter.mpr ⟨Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _,by
      rw [Finset.card_insert_of_notMem (fun h ↦ out j (sub h)),rank]⟩, ?_⟩
    let inst : Nonempty (Fin n) := ⟨x j⟩
    apply Finset.card_le_one_iff_subset_singleton.mpr ⟨x j,?_⟩
    intro v hv; exact Finset.mem_singleton.mpr ((Finset.mem_insert.mp (Finset.mem_sdiff.mp hv).1)
      |>.resolve_right (fun h ↦ (Finset.mem_sdiff.mp hv).2 (sub h)))
  have shape (j : I × Bool) {e} (he : e ∈ vertexLink G (x j)) : e ∈ U.powersetCard r := by
    obtain ⟨away,hit⟩ := mem_vertexLink.mp he
    obtain ⟨top,one⟩ := Finset.mem_filter.mp (host hit)
    have rank := (Finset.mem_powersetCard.mp top).2
    rw [Finset.card_insert_of_notMem away] at rank
    refine Finset.mem_powersetCard.mpr ⟨fun v hv ↦ ?_,by omega⟩
    by_contra absent
    have xx : x j ∈ insert (x j) e \ U := Finset.mem_sdiff.mpr ⟨Finset.mem_insert_self ..,out j⟩
    exact away ((Finset.card_le_one.mp one _ xx _ (Finset.mem_sdiff.mpr
      ⟨Finset.mem_insert_of_mem hv,absent⟩)).symm ▸ hv)
  refine ⟨fun i z ↦ ⟨fun _ he ↦ shape _ he,?_⟩,fun s hs ↦ ?_⟩
  · let j := (i,z)
    have im : (vertexLink G (x j)).image (insert (x j)) = G.filter (x j ∈ ·) := by
      ext e; constructor
      · intro he; obtain ⟨b,hb,rfl⟩ := Finset.mem_image.mp he
        exact Finset.mem_filter.mpr ⟨(mem_vertexLink.mp hb).2,Finset.mem_insert_self ..⟩
      · intro he; obtain ⟨eg,xe⟩ := Finset.mem_filter.mp he
        exact Finset.mem_image.mpr ⟨e.erase (x j),mem_vertexLink.mpr ⟨Finset.notMem_erase _ _,by
          rwa [Finset.insert_erase xe]⟩, Finset.insert_erase xe⟩
    rw [← im,Finset.card_image_of_injOn]; intro e he b hb eq
    exact (Finset.erase_insert (mem_vertexLink.mp he).1).symm.trans ((congrArg
      (fun s : Finset (Fin n) ↦ s.erase (x j)) eq).trans
        (Finset.erase_insert (mem_vertexLink.mp hb).1))
  · let B := base \ G
    let D := Finset.univ.biUnion fun i ↦ (U.powersetCard r \ (H i false ∩ H i true)).image
      (insert (x (i,false)))
    have inc : D ⊆ B ∪ B.image (Finset.image p) := by
      intro e he; obtain ⟨i,_,cover⟩ := Finset.mem_biUnion.mp he
      obtain ⟨f,hf,rfl⟩ := Finset.mem_image.mp cover
      obtain ⟨fr,miss⟩ := Finset.mem_sdiff.mp hf
      have no (z : Bool) : x (i,z) ∉ f := fun h ↦ out _ ((Finset.mem_powersetCard.mp fr).1 h)
      by_cases left : insert (x (i,false)) f ∈ G
      · have right : insert (x (i,true)) f ∉ G := fun h ↦ miss (Finset.mem_inter.mpr
          ⟨mem_vertexLink.mpr ⟨no false,left⟩,mem_vertexLink.mpr ⟨no true,h⟩⟩)
        apply Finset.mem_union_right _ (Finset.mem_image.mpr ⟨_,Finset.mem_sdiff.mpr
          ⟨legit (i,true) f fr,right⟩,?_⟩)
        rw [Finset.image_insert,swap,stays (Finset.mem_powersetCard.mp fr).1]; rfl
      · exact Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨legit (i,false) f fr,left⟩)
    have le := Finset.card_le_card (Finset.filter_subset_filter (s ⊆ ·) inc)
    rw [Finset.filter_union] at le
    apply le.trans ((Finset.card_union_le _ _).trans ?_)
    have cmp : ((B.image (Finset.image p)).filter (s ⊆ ·)).card ≤ d := by
      apply le_trans _ (missing (s.image p.symm) (by rw [Finset.card_image_of_injective _
        p.symm.injective,hs]))
      apply Finset.card_le_card_of_injOn (Finset.image p.symm) _
        (Finset.image_injective p.symm.injective).injOn
      intro e he; obtain ⟨im,sub⟩ := Finset.mem_filter.mp he
      obtain ⟨b,hb,rfl⟩ := Finset.mem_image.mp im
      have eq : (b.image p).image p.symm = b := by simp [Finset.image_image]
      exact Finset.mem_filter.mpr ⟨eq.symm ▸ hb,Finset.image_mono _ sub⟩
    have lhs : (B.filter (s ⊆ ·)).card ≤ d := missing s hs; omega

end MathlibExt.Combinatorics.UniversalCycles
