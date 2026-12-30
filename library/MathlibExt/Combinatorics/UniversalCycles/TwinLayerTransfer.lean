/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Combinatorics.UniversalCycles.PairRelabel
public import MathlibExt.Combinatorics.UniversalCycles.ReverseClearing

/-!
# Comparing the two physical cones before and after forward clearing
-/

namespace MathlibExt.Combinatorics.UniversalCycles

private theorem cone_shape {V : Type*} [DecidableEq V] (S e : Finset V) (v : V) (out : v ∉ S)
    (sub : e ⊆ S) : insert v e \ S = {v} := by
  ext z; simp only [Finset.mem_sdiff,Finset.mem_insert,Finset.mem_singleton]; grind

private theorem cone_image {V : Type*} [DecidableEq V] (p : Equiv.Perm V) (S e : Finset V)
    (v : V) (fix : ∀ y ∈ S, p y = y) (sub : e ⊆ S) : (insert v e).image p = insert (p v) e := by
  rw [Finset.image_insert]; apply congrArg (insert (p v))
  exact (Finset.image_congr (g := id) (fun y hy ↦ fix y (sub hy))).trans Finset.image_id

/-- **Exact equality before forward clearing.** Fix $k\ge3$, $a,t>0$ and any disjoint
pairs of exterior tags. In a sufficiently dense uniform $k$-graph with exterior size
at least $n/a$, one physical cycle packing makes the two cones of every inner face
agree in availability at the paired tags. It misses all wholly inner edges and has
maximum $(k-1)$-degree at most $n/t$. Edges in higher layers can remain; unused
exterior vertices need not be paired.

Source: [S. Glock, F. Joos, D. Kühn and D. Osthus, *Euler tours in hypergraphs*
(arXiv:1808.07720v2, §1.2, Theorem 2, p. 2, target tour problem; here: vertex links; physical
preconditioning of paired cones)][glockJoosKuhnOsthus2020]. -/
public theorem precondition_exterior_pairs (k a t : ℕ) (hk : 3 ≤ k) (ha : 0 < a) (ht : 0 < t) :
    ∃ d N : ℕ, 0 < d ∧ ∀ n ≥ N, ∀ (I : Type) (S : Finset (Fin n)) (x : I × Bool ↪ Fin n)
      (G : Finset (Finset (Fin n))), (∀ j, x j ∉ S) → n ≤ a*(Finset.univ \ S).card →
      G ⊆ Finset.univ.powersetCard k → (∀ s : Finset (Fin n), s.card = k-1 →
        ((Finset.univ.powersetCard k \ G).filter (s ⊆ ·)).card ≤ n/d) →
      ∃ P ⊆ G, HasCyclePartition k P ∧ Disjoint P (S.powersetCard k) ∧
        (∀ i, ∀ e ⊆ S, insert (x (i,false)) e ∈ G \ P ↔ insert (x (i,true)) e ∈ G \ P) ∧
        ∀ s : Finset (Fin n), s.card = k-1 → (P.filter (s ⊆ ·)).card ≤ n/t := by
  classical
  obtain ⟨d,N,dp,go⟩ := precondition_one_exterior k a t hk ha ht
  refine ⟨d,N,dp,?_⟩
  intro n big I S x G outside size sub holes
  obtain ⟨p,swap,fix,_⟩ := exterior_pair_involution x
  obtain ⟨P,inG,part,safe,pairs,cost⟩ := go n big S p G size sub holes
  refine ⟨P,inG,part,safe,fun i e es ↦ ?_,cost⟩
  have same (z : Bool) := pairs (insert (x (i,z)) e) (by rw [cone_shape S e _ (outside _) es]; simp)
  have im (z : Bool) : (insert (x (i,z)) e).image p = insert (x (i,!z)) e := by
    rw [cone_image p S e _ (fun y hy ↦ fix y fun j eq ↦ outside j (eq.symm ▸ hy)) es,swap]
  rw [same false,same true,im,im]; exact and_comm

/-- **Directional loss after symmetric availability.** Let the represented tags be distinct and
outside $U$. Before removing $P$ from $F$, suppose every subset of $U$ has the same coned
availability at both members of each pair. Assume also that every residual link at a represented
tag consists of $r$-subsets of $U$. If the $(r+1)$-edges of $P$ with at most one exterior letter
have maximum $r$-degree at most $D$, the union of the residual symmetric differences, each coned
at its pair's first tag, has maximum $r$-degree at most $2D$.

Source: [S. Glock, F. Joos, D. Kühn and D. Osthus, *Euler tours in hypergraphs*
(arXiv:1808.07720v2, §1.2, Theorem 2, p. 2, target tour problem; here: vertex links; separating
directional and common losses)][glockJoosKuhnOsthus2020]. -/
public theorem directional_loss_after_symmetry {I : Type*} [Fintype I] {n r D : ℕ}
    (U : Finset (Fin n)) (x : I × Bool ↪ Fin n) (out : ∀ j, x j ∉ U)
    (F P : Finset (Finset (Fin n))) (same : ∀ i, ∀ f ⊆ U,
      insert (x (i, false)) f ∈ F ↔ insert (x (i, true)) f ∈ F) :
    let H := fun i z ↦ vertexLink (F \ P) (x (i,z))
    let spent := lowerLayers Finset.univ U (r+1) 1 ∩ P
    (∀ i z, H i z ⊆ U.powersetCard r) → (∀ s : Finset (Fin n), s.card = r →
      (spent.filter (s ⊆ ·)).card ≤ D) → ∀ s : Finset (Fin n), s.card = r →
      ((Finset.univ.biUnion fun i ↦ ((H i false \ H i true) ∪ (H i true \ H i false)).image
        (insert (x (i,false)))).filter (s ⊆ ·)).card ≤ 2*D := by
  classical
  intro H spent shape cost s hs
  obtain ⟨p,swap,fix,_⟩ := exterior_pair_involution x
  let rel := spent.image (Finset.image p)
  have project (i) (z : Bool) {f : Finset (Fin n)} (hf : f ∈ H i z \ H i (!z)) :
      insert (x (i,!z)) f ∈ spent := by
    obtain ⟨live,other⟩ := Finset.mem_sdiff.mp hf
    obtain ⟨sub,rank⟩ := Finset.mem_powersetCard.mp (shape i z live)
    have absent : x (i,!z) ∉ f := fun h ↦ out _ (sub h)
    have one := (Finset.mem_sdiff.mp (mem_vertexLink.mp live).2).1
    have ok : insert (x (i,!z)) f ∈ F := by
      cases z
      · exact (same i f sub).mp one
      · exact (same i f sub).mpr one
    refine Finset.mem_inter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_powersetCard.mpr
      ⟨Finset.subset_univ _,by rw [Finset.card_insert_of_notMem absent,rank]⟩,
      by rw [cone_shape U f _ (out _) sub]; simp⟩,?_⟩
    by_contra no; exact other (mem_vertexLink.mpr ⟨absent,Finset.mem_sdiff.mpr ⟨ok,no⟩⟩)
  have inc : (Finset.univ.biUnion fun i ↦ ((H i false \ H i true) ∪ (H i true \ H i false)).image
      (insert (x (i,false)))) ⊆ spent ∪ rel := by
    intro e he; obtain ⟨i,_,mem⟩ := Finset.mem_biUnion.mp he
    obtain ⟨f,hf,rfl⟩ := Finset.mem_image.mp mem
    rcases Finset.mem_union.mp hf with left | right
    · have sub := (Finset.mem_powersetCard.mp (shape i false (Finset.mem_sdiff.mp left).1)).1
      apply Finset.mem_union_right _ (Finset.mem_image.mpr ⟨_,project i false left,?_⟩)
      rw [cone_image p U f _ (fun y hy ↦ fix y fun j eq ↦ out j (eq.symm ▸ hy)) sub,swap]; rfl
    · exact Finset.mem_union_left _ (project i true right)
  have estimate := Finset.card_le_card (Finset.filter_subset_filter (s ⊆ ·) inc)
  rw [Finset.filter_union] at estimate; apply (estimate.trans (Finset.card_union_le ..)).trans
  have other : (rel.filter (s ⊆ ·)).card ≤ D := by
    have rank := (Finset.card_image_of_injective s p.symm.injective).trans hs
    apply le_trans _ (cost (s.image p.symm) rank)
    apply Finset.card_le_card_of_injOn (Finset.image p.symm) _
      (Finset.image_injective p.symm.injective).injOn
    intro e he; obtain ⟨im,sub⟩ := Finset.mem_filter.mp he
    obtain ⟨f,hf,rfl⟩ := Finset.mem_image.mp im
    have eq : (f.image p).image p.symm = f := by simp [Finset.image_image]
    exact Finset.mem_filter.mpr ⟨eq.symm ▸ hf,Finset.image_mono _ sub⟩
  have main := cost s hs; omega

end MathlibExt.Combinatorics.UniversalCycles
