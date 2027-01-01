/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Combinatorics.UniversalCycles.PacketExchange
public import MathlibExt.Combinatorics.UniversalCycles.PaymentArea

/-!
# Equalizing one packet without mixing letters from different old roots in a word
-/

namespace MathlibExt.Combinatorics.UniversalCycles

private def column {n s r : ℕ} (g : Fin s × Fin r ↪ Fin n) (i : Fin s) : Fin r ↪ Fin n :=
  ⟨fun j ↦ g (i,j), fun _ _ eq ↦ congrArg Prod.snd (g.injective eq)⟩

private theorem different_columns {n s r : ℕ} (hr : 0 < r) (g : Fin s × Fin r ↪ Fin n) :
    Function.Injective fun i ↦ Finset.univ.image (column g i) := by
  intro i j eq
  change Finset.univ.image (column g i) = Finset.univ.image (column g j) at eq
  have hit := eq ▸ Finset.mem_image_of_mem (column g i) (Finset.mem_univ (⟨0,hr⟩ : Fin r))
  obtain ⟨l,_,same⟩ := Finset.mem_image.mp hit
  have indices : (j,l) = (i,(⟨0,hr⟩ : Fin r)) := g.injective same
  exact (congrArg Prod.fst indices).symm

/-- **Neutral repair with one-root traces for every selected word.** Take at most $b$
distinct rank-$r$ roots, $r>0$, each on one of two sides, with at least one root. The two
root counts become multiples of $r+1$ on adding the same $p\le r+1$. A fresh alphabet
of sufficiently large constant size, disjoint from every root, yields one common family
$B$. On each side $B$ plus that side's roots partitions into simple paths of $r+1$ edges.
Every common edge meets the fresh alphabet, and every entire selected word lies in one
old root together with the fresh alphabet. Thus the same support assertion applies to
its half-swapped windows, not just to its forward edges.

Source: [S. Glock, D. Kühn, A. Lo and D. Osthus, *The existence of designs via iterative
absorption: hypergraph $F$-designs for arbitrary $F$* (abstract, design and absorption framework;
here: transformers; root-local neutral packet)][glockKuhnLoOsthus2023]. -/
public theorem neutral_discrepancy_packet (r b : ℕ) (hr : 0 < r) : ∃ m : ℕ, 0 < m ∧ ∀ n : ℕ,
    ∀ (I : Type) [Fintype I] [Nonempty I], Fintype.card I ≤ b → ∀ (e : I → Finset (Fin n))
      (side : I → Bool) (Y : Finset (Fin n)), Function.Injective e → (∀ i, (e i).card = r) →
      (∀ i, Disjoint (e i) Y) → m ≤ Y.card → (∃ p ≤ r + 1, ∀ z,
        r + 1 ∣ (Finset.univ.filter (side · = z)).card + p) →
      ∃ B : Finset (Finset (Fin n)), (∀ s ∈ B, s.card = r ∧ (s ∩ Y).Nonempty) ∧
        ∀ z, AdmissiblePaths r (r + 1) (B ∪ (Finset.univ.filter (side · = z)).image e)
          (fun w ↦ ∃ i, Finset.univ.image w ⊆ e i ∪ Y) := by
  classical
  obtain ⟨m,hm,area⟩ := fresh_payment_area r (r + 1) (b + (r + 1)) b hr (Nat.le_succ _)
  refine ⟨m,hm,?_⟩
  intro n I fi inhabited small e side Y distinct rank oldFree room pad
  obtain ⟨s,short,div⟩ := pad
  obtain ⟨pidx⟩ := Function.Embedding.nonempty_of_card_le (α := I) (β := Fin b) (by simpa)
  obtain ⟨idx⟩ := Function.Embedding.nonempty_of_card_le (α := I ⊕ Fin s) (β := Fin (b + (r+1)))
    (by simp; omega)
  obtain ⟨grid,point,A,blocks,privateIn,aux,pay⟩ := area n Y room
  let D := Finset.univ.image grid
  let K := Finset.univ.image point
  let payWord (j : I ⊕ Fin s) := column grid (idx j)
  let edge (j : I ⊕ Fin s) := Finset.univ.image (payWord j)
  let f (i : I) := edge (.inl i)
  let pivot (i : I) := point (pidx i)
  let padding := (Finset.univ : Finset (Fin s)).image fun l ↦ edge (.inr l)
  have ep : Function.Injective edge := (different_columns hr grid).comp idx.injective
  have fInj : Function.Injective f := ep.comp Sum.inl_injective
  have pivInj : Function.Injective pivot := point.injective.comp pidx.injective
  have paid (j) : edge j ⊆ D := by
    intro y hy; obtain ⟨l,_,rfl⟩ := Finset.mem_image.mp hy
    exact Finset.mem_image_of_mem grid (Finset.mem_univ _)
  have card (j) : (edge j).card = r := by
    rw [show edge j = Finset.univ.image (payWord j) from rfl,
      Finset.card_image_of_injective _ (payWord j).injective]; simp
  have pivK (i) : pivot i ∈ K := Finset.mem_image_of_mem point (Finset.mem_univ _)
  have pivY (i) := privateIn (pivK i)
  have old {i x} (hx : x ∈ e i) : x ∉ Y := Finset.disjoint_left.mp (oldFree i) hx
  have new {j x} (hx : x ∈ edge j) : x ∈ Y \ K := blocks (paid j hx)
  have ordered (i) : ∃ w : Fin r ↪ Fin n, Finset.univ.image w = e i := by
    obtain ⟨u,hu⟩ := Finset.card_pos.mp (hr.trans_eq (rank i).symm)
    obtain ⟨w,im,_⟩ := order_edge_with_first_letter hr (e i) (rank i) u hu
    exact ⟨w,im⟩
  choose u image using ordered
  have ui (i j) : u i j ∈ e i := image i ▸ Finset.mem_image_of_mem _ (Finset.mem_univ _)
  have token (i j) : payWord (.inl i) j ∈ f i := Finset.mem_image_of_mem _ (Finset.mem_univ _)
  have slide (i) := slide_link_root (u i) (payWord (.inl i)) (pivot i)
    (fun j l eq ↦ old (ui i j) (eq ▸ (Finset.mem_sdiff.mp (new (token i l))).1))
    (fun j eq ↦ old (ui i j) (eq ▸ pivY i)) (fun l eq ↦
      (Finset.mem_sdiff.mp (new (token i l))).2 (eq ▸ pivK i))
  choose p q M front back pointed supp using slide
  have localize (i j) : p i j ∈ e i ∪ insert (pivot i) (f i) ∧
      q i j ∈ e i ∪ insert (pivot i) (f i) := by simpa only [image] using supp i j
  have support (i) (x) (hx : x ∈ e i ∪ insert (pivot i) (f i)) : x ∈ e i ∪ Y := by
    rcases Finset.mem_union.mp hx with h | h
    · exact Finset.mem_union_left _ h
    · rcases Finset.mem_insert.mp h with eq | h
      · exact Finset.mem_union_right _ (eq.symm ▸ pivY i)
      · exact Finset.mem_union_right _ (Finset.mem_sdiff.mp (new h)).1
  have member (i) (s) (hs : s ∈ M i) : s ∈ pathCopy r (r+1) (p i) := by
    rw [front]; exact Finset.mem_insert_of_mem hs
  have avoid {i j} {s} (hs : s ∈ M i) (hit : pivot j ∈ s) : j = i := by
    obtain ⟨l,_,eq⟩ := Finset.mem_image.mp ((path_window_support _ (member i _ hs)).1 hit)
    rcases Finset.mem_union.mp (eq ▸ (localize i l).1) with orig | last
    · exact (old orig (pivY j)).elim
    · rcases Finset.mem_insert.mp last with equal | t
      · exact pivInj equal
      · exact ((Finset.mem_sdiff.mp (new t)).2 (pivK j)).elim
  have cold (s') (hs : s' ∈ A ∪ padding) : s' ⊆ Y \ K := by
    rcases Finset.mem_union.mp hs with inA | inP
    · exact (aux _ inA).1
    · obtain ⟨l,_,rfl⟩ := Finset.mem_image.mp inP; exact (paid _).trans blocks
  have allRoots (i) : (e i).Nonempty := Finset.card_pos.mp (hr.trans_eq (rank i).symm)
  have notNew {i} {s'} (inc : s' ⊆ Y) : e i ≠ s' := fun eq ↦ by
    obtain ⟨v,hit⟩ := allRoots i; exact old hit (inc (eq ▸ hit))
  let good := fun w : Fin (r + (r+1) - 1) ↪ Fin n ↦ ∃ i, Finset.univ.image w ⊆ e i ∪ Y
  have words (i) : AdmissiblePaths r (r+1) (insert (e i) (M i)) good ∧
      AdmissiblePaths r (r+1) (insert (f i) (M i)) good := by
    refine ⟨admissible_paths_single (p i) (by simpa only [image] using front i) ⟨i,?_⟩,
      admissible_paths_single (q i) (back i) ⟨i,?_⟩⟩
    all_goals intro v hv; obtain ⟨l,_,rfl⟩ := Finset.mem_image.mp hv
    · exact support i _ (localize i l).1
    · exact support i _ (localize i l).2
  have padD : ∀ t ∈ padding, t ⊆ D ∧ t.card = r := by
    intro t ht; obtain ⟨l,_,rfl⟩ := Finset.mem_image.mp ht; exact ⟨paid _,card _⟩
  have dpad (z : Bool) : Disjoint padding ((Finset.univ.filter (side · = z)).image f) := by
    apply Finset.disjoint_left.mpr; intro t ht hf
    obtain ⟨l,_,rfl⟩ := Finset.mem_image.mp ht; obtain ⟨i,_,eq⟩ := Finset.mem_image.mp hf
    exact Sum.inl_ne_inr (ep eq)
  have payRows (z : Bool) : AdmissiblePaths r (r+1)
      ((A ∪ padding) ∪ (Finset.univ.filter (side · = z)).image f) good := by
    let L := padding ∪ (Finset.univ.filter (side · = z)).image f
    have into : L ⊆ D.powersetCard r := by
      intro t ht; rcases Finset.mem_union.mp ht with hp | hf
      · exact Finset.mem_powersetCard.mpr (padD t hp)
      · obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hf
        exact Finset.mem_powersetCard.mpr ⟨paid _, card _⟩
    have num : r + 1 ∣ L.card := by
      dsimp only [L]
      rw [Finset.card_union_of_disjoint (dpad z), Finset.card_image_of_injective _ fInj]
      have pi' : Function.Injective (fun l : Fin s ↦ edge (.inr l)) := ep.comp Sum.inr_injective
      dsimp only [padding]; rw [Finset.card_image_of_injective _ pi',
        Finset.card_univ, Fintype.card_fin, Nat.add_comm s]; exact div z
    obtain ⟨C,sep,eq⟩ := pay L into num
    refine ⟨C,sep,eq.trans (Finset.union_assoc ..).symm,fun w hw ↦ ⟨Classical.choice inhabited,?_⟩⟩
    intro v hv; obtain ⟨j,_,rfl⟩ := Finset.mem_image.mp hv
    obtain ⟨t,ht,hit⟩ := link_path_vertex_in_face hr w j
    have used := eq ▸ Finset.mem_biUnion.mpr ⟨w,hw,ht⟩
    apply Finset.mem_union_right
    rcases Finset.mem_union.mp used with ha | hl
    · exact (Finset.mem_sdiff.mp ((aux t ha).1 hit)).1
    · exact (Finset.mem_sdiff.mp (blocks ((Finset.mem_powersetCard.mp (into hl)).1 hit))).1
  have joined := slide_packet_exchange e f side M (A ∪ padding) good distinct fInj
    (fun _ j ↦ notNew ((paid (.inl j)).trans (blocks.trans Finset.sdiff_subset)))
    (fun i j hm ↦ old (pointed j _ hm) (pivY j))
    (fun i j hm ↦ (Finset.mem_sdiff.mp (new (pointed j _ hm))).2 (pivK j))
    (fun i ha ↦ notNew ((cold _ ha).trans Finset.sdiff_subset) rfl) (fun i hf ↦ by
      rcases Finset.mem_union.mp hf with ha | hp
      · exact (aux _ ha).2 (paid (.inl i))
      · obtain ⟨l,_,eq⟩ := Finset.mem_image.mp hp; exact Sum.inr_ne_inl (ep eq))
    (fun i ↦ Finset.disjoint_left.mpr fun t hm ha ↦ (Finset.mem_sdiff.mp
      (cold _ ha (pointed i _ hm))).2 (pivK i)) (fun i j ne ↦ Finset.disjoint_left.mpr
        fun t hi hj ↦ ne (avoid hj (pointed i _ hi))) words payRows
  refine ⟨_,fun t ht ↦ ?_,joined⟩
  have windowRank (i : I) {t} (ht : t ∈ A ∪ padding) : t.card = r := by
    have part := payRows (side i)
    obtain ⟨C,_,eq,_⟩ := part
    obtain ⟨w,_,hw⟩ := Finset.mem_biUnion.mp (eq.symm ▸ Finset.mem_union_left _ ht)
    exact (path_window_support _ hw).2
  rcases Finset.mem_union.mp ht with former | paidPart
  · rcases Finset.mem_union.mp former with mid | endFace
    · obtain ⟨i,_,hm⟩ := Finset.mem_biUnion.mp mid
      exact ⟨(path_window_support _ (member i t hm)).2, pivot i,
        Finset.mem_inter.mpr ⟨pointed i t hm,pivY i⟩⟩
    · obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp endFace
      have inc := (paid (.inl i)).trans (blocks.trans Finset.sdiff_subset)
      rw [Finset.inter_eq_left.mpr inc]
      exact ⟨card _, Finset.card_pos.mp (hr.trans_eq (card _).symm)⟩
  · have size := windowRank (Classical.choice inhabited) paidPart
    rw [Finset.inter_eq_left.mpr ((cold _ paidPart).trans Finset.sdiff_subset)]
    exact ⟨size, Finset.card_pos.mp (hr.trans_eq size.symm)⟩

end MathlibExt.Combinatorics.UniversalCycles
