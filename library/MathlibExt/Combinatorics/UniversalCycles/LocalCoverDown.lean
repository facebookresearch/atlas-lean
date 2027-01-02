/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Combinatorics.UniversalCycles.PhysicalCoverDown
import MathlibExt.Combinatorics.UniversalCycles.CutEmbedding

/-!
# Restricting the physical cover-down to a prescribed outer set
-/

namespace MathlibExt.Combinatorics.UniversalCycles

private theorem layer_image {A B : Type*} [DecidableEq B] (g : A ↪ B)
    (S : Finset A) (k : ℕ) : (S.powersetCard k).image (Finset.image g) =
      (S.image g).powersetCard k := by
  ext e; constructor
  · intro h; obtain ⟨f,hf,rfl⟩ := Finset.mem_image.mp h
    obtain ⟨sub,sz⟩ := Finset.mem_powersetCard.mp hf
    exact Finset.mem_powersetCard.mpr ⟨Finset.image_mono _ sub,
      (Finset.card_image_of_injective _ g.injective).trans sz⟩
  · intro h; obtain ⟨sub,sz⟩ := Finset.mem_powersetCard.mp h
    obtain ⟨f,fs,rfl⟩ := Finset.subset_image_iff.mp sub
    exact Finset.mem_image_of_mem _ (Finset.mem_powersetCard.mpr ⟨fs,
      (Finset.card_image_of_injective _ g.injective).symm.trans sz⟩)

/-- **Protected physical packing at the size of the outer set.** Fix $r\ge2$ and
$a>0$. Choose the input tolerance before the output precision $t>0$. For sufficiently
large $|U|$, suppose $Y\subseteq V\subseteq U$, and both $Y$ and $U\setminus V$ have
size at least $|U|/a$. In an $(r+1)$-graph on $U$ suppose $2(r+1)$ divides its edge
count, $r+1$ divides each vertex degree and at most $|U|/d$ extensions are absent per
$r$-set. There is a tight double cycle packing covering all edges outside
$V$. Every inner payment meets $Y$ and its maximum $r$-degree is at most $|U|/t$,
regardless of the number of ambient vertices outside $U$.

Source: [S. Glock, F. Joos, D. Kühn and D. Osthus, *Euler tours in hypergraphs*
(arXiv:1808.07720v2, §1.2, Theorem 2, p. 2, target tour problem; here: cover-down; restriction to
the induced alphabet)][glockJoosKuhnOsthus2020]. -/
public theorem local_physical_cover_down (r a : ℕ) (hr : 2 ≤ r) (ha : 0 < a) :
    ∃ d : ℕ, 0 < d ∧ ∀ t > 0, ∃ N : ℕ, ∀ n : ℕ, ∀ U V Y : Finset (Fin n), N ≤ U.card →
      V ⊆ U → Y ⊆ V → U.card ≤ a * Y.card → U.card ≤ a * (U \ V).card →
      ∀ G ⊆ U.powersetCard (r + 1), 2 * (r + 1) ∣ G.card → (∀ z, r + 1 ∣ (G.filter (z ∈ ·)).card) →
      (∀ s : Finset (Fin n), s.card = r → ((U.powersetCard (r+1) \ G).filter (s ⊆ ·)).card ≤
        U.card/d) → ∃ Q ⊆ G, HasCyclePartition (r+1) Q ∧ G \ Q ⊆ V.powersetCard (r+1) ∧
        (∀ e ∈ V.powersetCard (r+1) ∩ Q, (e ∩ Y).Nonempty) ∧ ∀ s : Finset (Fin n), s.card = r →
          ((V.powersetCard (r+1) ∩ Q).filter (s ⊆ ·)).card ≤ U.card/t := by
  classical
  obtain ⟨d,dp,step⟩ := physical_cover_down r a hr ha
  refine ⟨d,dp,fun t ht ↦ ?_⟩; obtain ⟨N,go⟩ := step t ht; refine ⟨N,?_⟩
  intro n U V Y big vu yv pool outer G sub count deg miss
  let g := U.equivFin.symm.toEmbedding.trans (Function.Embedding.subtype (· ∈ U))
  have onto : Finset.univ.image g = U := by
    ext z; constructor
    · intro h; obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp h; exact (U.equivFin.symm i).property
    · intro h; refine Finset.mem_image.mpr ⟨U.equivFin ⟨z,h⟩,Finset.mem_univ _,?_⟩
      exact congrArg Subtype.val (U.equivFin.symm_apply_apply ⟨z,h⟩)
  obtain ⟨V₀,_,imV⟩ := Finset.subset_image_iff.mp (onto.symm ▸ vu)
  obtain ⟨Y₀,subY,imY⟩ := Finset.subset_image_iff.mp (imV.symm ▸ yv)
  have imFull := (layer_image g Finset.univ (r+1)).trans (congrArg (Finset.powersetCard (r+1)) onto)
  have imIn := (layer_image g V₀ (r+1)).trans (congrArg (Finset.powersetCard (r+1)) imV)
  obtain ⟨G₀,raw,imG⟩ := Finset.subset_image_iff.mp (imFull.symm ▸ sub)
  have card (S : Finset (Fin U.card)) := Finset.card_image_of_injective S g.injective
  have card' (F : Finset (Finset (Fin U.card))) := Finset.card_image_of_injective F
    (Finset.image_injective g.injective)
  have imX := Finset.image_sdiff (f := g) Finset.univ V₀ g.injective
  rw [onto,imV] at imX
  have missing (s : Finset (Fin U.card)) (hs : s.card = r) :
      ((Finset.univ.powersetCard (r+1) \ G₀).filter (s ⊆ ·)).card ≤ U.card/d := by
    rw [← mapped_star_card g,Finset.image_sdiff _ _ (Finset.image_injective g.injective),imFull,imG]
    exact miss _ ((card s).trans hs)
  have degree (z : Fin U.card) : r+1 ∣ (G₀.filter (z ∈ ·)).card := by
    have eq := mapped_star_card g G₀ {z}; rw [imG] at eq
    simp only [Finset.image_singleton,Finset.singleton_subset_iff] at eq
    exact eq ▸ deg (g z)
  obtain ⟨Q,legal,part,left,safe,cost⟩ := go U.card big V₀ Y₀ G₀ subY
    ((imY ▸ card Y₀) ▸ pool) ((imX ▸ card (Finset.univ \ V₀)) ▸ outer) raw
    ((imG ▸ card' G₀) ▸ count) degree missing
  let f := Finset.image g
  have imSpent := Finset.image_inter (V₀.powersetCard (r+1)) Q (Finset.image_injective g.injective)
  rw [imIn] at imSpent
  refine ⟨Q.image f,imG ▸ Finset.image_mono _ legal,cycle_partition_image part g,?_,?_,?_⟩
  · rw [← imG,← Finset.image_sdiff _ _ (Finset.image_injective g.injective),← imIn]
    exact Finset.image_mono _ left
  · intro e he; obtain ⟨l,hl,rfl⟩ := Finset.mem_image.mp (imSpent.symm ▸ he)
    obtain ⟨z,hz⟩ := safe l hl; exact ⟨g z,Finset.mem_inter.mpr
      ⟨Finset.mem_image_of_mem _ (Finset.mem_inter.mp hz).1,imY ▸ Finset.mem_image_of_mem _
        (Finset.mem_inter.mp hz).2⟩⟩
  · intro s hs; by_cases su : s ⊆ U
    · obtain ⟨z,_,rfl⟩ := Finset.subset_image_iff.mp (onto.symm ▸ su)
      change (((V.powersetCard (r+1)) ∩ Q.image (Finset.image g)).filter (z.image g ⊆ ·)).card ≤ _
      rw [← imSpent,mapped_star_card]; exact cost z ((card z).symm.trans hs)
    · rw [Finset.filter_eq_empty_iff.mpr (fun e he inc ↦ su (inc.trans
        ((Finset.mem_powersetCard.mp (Finset.mem_inter.mp he).1).1.trans vu))),Finset.card_empty]
      exact Nat.zero_le _

end MathlibExt.Combinatorics.UniversalCycles
