/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Combinatorics.UniversalCycles.PacketPlacement
public import Mathlib.Data.Fintype.Sum

/-!
# Common fresh alphabets for simultaneous packets, relative to one root at a time
-/

namespace MathlibExt.Combinatorics.UniversalCycles

/-- **Common-supply order for sparse root-relative cliques.** Fix $k,a>0$ and natural bounds
$b,m$. There is $h$ such that for each $t>0$ some $d>0,N$ work for all $n\ge N$. Suppose the root
packets are pairwise edge-disjoint, with at most $b$ sets of size $k$ each, and their union has
maximum $(k-1)$-degree at most $\lfloor n/d\rfloor$. For every family of at most $h$ sets of size
$k-1$, at least $\lfloor n/a\rfloor$ letters of $Y$ must give host edges upon insertion into
every set. Each packet can then choose $m$ distinct letters in $Y$ outside the union of its
roots. For each root, take all $k$-subsets of that root together with the packet's chosen
letters. The resulting edge families of different packets are disjoint, each edge other than the
packet's roots lies in the host, and the union has maximum $(k-1)$-degree at most $\lfloor
n/t\rfloor$.

Source: [S. Glock, D. Kühn, A. Lo and D. Osthus, *The existence of designs via iterative
absorption: hypergraph $F$-designs for arbitrary $F$* (abstract, design and absorption framework;
here: rooted embeddings; sparse relative cliques for discrepancy packets)][glockKuhnLoOsthus2023].
-/
public theorem relative_cliques_fixed_supply (k b m a : ℕ) (hk : 0 < k) (ha : 0 < a) :
    ∃ h : ℕ, ∀ t > 0, ∃ d N : ℕ, 0 < d ∧ ∀ n ≥ N, ∀ (I : Type) [Fintype I]
      (L : I → Finset (Finset (Fin n)))
      (Y : Finset (Fin n)) (G : Finset (Finset (Fin n))), (∀ i, (L i).card ≤ b) →
      (∀ i j, i ≠ j → Disjoint (L i) (L j)) → (∀ i, ∀ l ∈ L i, l.card = k) →
      (∀ s : Finset (Fin n), s.card = k - 1 →
        ((Finset.univ.biUnion L).filter (s ⊆ ·)).card ≤ n / d) →
      (∀ T : Finset (Finset (Fin n)), T.card ≤ h → (∀ s ∈ T, s.card = k - 1) →
        n / a ≤ (Y.filter fun v ↦ ∀ s ∈ T, insert v s ∈ G).card) →
      ∃ z : I → (Fin m ↪ Fin n), let pool := fun i ↦ Finset.univ.image (z i)
        let E := fun i ↦ (L i).biUnion fun l ↦ (l ∪ pool i).powersetCard k
        (∀ i, pool i ⊆ Y ∧ Disjoint (pool i) ((L i).biUnion id)) ∧
        (∀ i, E i \ L i ⊆ G) ∧ (∀ i j, i ≠ j → Disjoint (E i) (E j)) ∧
        ∀ s : Finset (Fin n), s.card = k - 1 →
          ((Finset.univ.biUnion E).filter (s ⊆ ·)).card ≤ n / t := by
  classical
  let H := b * k + m
  let h := max k (max (2 + H) (2 ^ H))
  have kh : k ≤ h := le_max_left ..
  have hh : 2 + H ≤ h := (le_max_left ..).trans (le_max_right ..)
  have ph : 2 ^ H ≤ h := (le_max_right ..).trans (le_max_right ..)
  refine ⟨h,fun t ht ↦ ?_⟩
  obtain ⟨d, N, hd, place⟩ := sparse_packet_placement k h a t hk kh (by omega) ha ht
  refine ⟨d, max 1 N, hd, ?_⟩
  intro n hn I fi L Y G size sep ranks degree supply
  let old (i : I) := (L i).biUnion id
  let V (i : I) := ↥(old i) ⊕ Fin m
  let D (i : I) : Finset (V i) := Finset.univ.image Sum.inl
  let f (i : I) : V i → Fin n := Sum.elim Subtype.val (fun _ ↦ ⟨0,by omega⟩)
  let F (i : I) := ((Finset.univ : Finset (V i)).powersetCard k).filter
    fun e ↦ ∃ l ∈ L i, (e ∩ D i).image (f i) ⊆ l
  have vc (i) : Fintype.card (V i) ≤ H := by
    have oc : (old i).card ≤ b * k := Finset.card_biUnion_le.trans (by
      have sum := Finset.sum_congr rfl (fun l (hl : l ∈ L i) ↦ ranks i l hl)
      rw [show (∑ l ∈ L i, (id l).card) = (L i).card * k by simpa using sum]
      exact Nat.mul_le_mul_right k (size i))
    simpa [V,H] using Nat.add_le_add_right oc m
  have uniform (i) (e) (he : e ∈ F i) := (Finset.mem_powersetCard.mp (Finset.mem_filter.mp he).1).2
  have fixed (i) : Set.InjOn (f i) (D i) := by
    intro u hu v hv eq
    obtain ⟨u, _, rfl⟩ := Finset.mem_image.mp hu; obtain ⟨v, _, rfl⟩ := Finset.mem_image.mp hv
    exact congrArg Sum.inl (Subtype.ext eq)
  have oldRoot (i) (e) (he : e ∈ F i) (inc : e ⊆ D i) : e.image (f i) ∈ L i := by
    obtain ⟨l,hl,sub⟩ := (Finset.mem_filter.mp he).2
    rw [Finset.inter_eq_left.mpr inc] at sub
    have eq := Finset.eq_of_subset_of_card_le sub (by
      rw [Finset.card_image_of_injOn ((fixed i).mono inc), uniform i e he, ranks i l hl])
    exact eq.symm ▸ hl
  obtain ⟨g, keep, fresh, real, dis, bounds⟩ := place n ((le_max_right ..).trans hn) I V F D f L Y G
    (fun i ↦ ⟨(vc i).trans (by omega), (Finset.card_filter_le ..).trans
      ((Finset.card_le_card (fun e he ↦
        Finset.mem_powerset.mpr (Finset.mem_powersetCard.mp he).1)).trans (by
        rw [Finset.card_powerset, Finset.card_univ]
        exact (Nat.pow_le_pow_right (by decide) (vc i)).trans ph))⟩)
    uniform fixed sep ranks (fun _ _ he ↦ (Finset.mem_filter.mp he).2)
    (fun i j e he s hs ei si eq ↦ by
      by_contra ne
      exact Finset.disjoint_left.mp (sep i j ne) (oldRoot i e he ei) (eq.symm ▸ oldRoot j s hs si))
    degree supply
  let z (i : I) := (Function.Embedding.inr : Fin m ↪ V i).trans (g i)
  let pool (i : I) := Finset.univ.image (z i)
  have left (i) (v : ↥(old i)) : g i (.inl v) = v.val :=
    keep i _ (Finset.mem_image_of_mem _ (Finset.mem_univ v))
  have away (i) (v : Fin m) : z i v ∉ old i := fun hv ↦ by
    have eq := (g i).injective ((left i ⟨_,hv⟩).symm : g i (.inr v) = g i (.inl ⟨_,hv⟩))
    exact Sum.inr_ne_inl eq
  have inside (i l) (hl : l ∈ L i) : l ⊆ old i := fun v hv ↦ Finset.mem_biUnion.mpr ⟨l,hl,hv⟩
  let E (i : I) := (L i).biUnion fun l ↦ (l ∪ pool i).powersetCard k
  have contained (i) : E i ⊆ (F i).image (Finset.image (g i)) := by
    intro s hs; obtain ⟨l,hl,hsl⟩ := Finset.mem_biUnion.mp hs
    obtain ⟨sub,rank⟩ := Finset.mem_powersetCard.mp hsl
    let e := Finset.univ.filter fun p : V i ↦ g i p ∈ s
    have eq : e.image (g i) = s := by
      apply Finset.Subset.antisymm
      · intro v hv; obtain ⟨p,hp,rfl⟩ := Finset.mem_image.mp hv; exact (Finset.mem_filter.mp hp).2
      · intro v hv; rcases Finset.mem_union.mp (sub hv) with vl | vy
        · let p : V i := .inl ⟨v,inside i l hl vl⟩
          have value : g i p = v := left i _
          exact Finset.mem_image.mpr ⟨p,Finset.mem_filter.mpr ⟨Finset.mem_univ _,
            value.symm ▸ hv⟩,value⟩
        · obtain ⟨j,_,rfl⟩ := Finset.mem_image.mp vy
          exact Finset.mem_image.mpr ⟨.inr j,Finset.mem_filter.mpr ⟨Finset.mem_univ _,hv⟩,rfl⟩
    have esize := (Finset.card_image_of_injective e (g i).injective).symm.trans
      ((congrArg Finset.card eq).trans rank)
    refine Finset.mem_image.mpr ⟨e,Finset.mem_filter.mpr ⟨Finset.mem_powersetCard.mpr
      ⟨Finset.subset_univ _,esize⟩,l,hl,?_⟩,eq⟩
    intro v hv; obtain ⟨p,hp,rfl⟩ := Finset.mem_image.mp hv
    obtain ⟨ep,dp⟩ := Finset.mem_inter.mp hp; obtain ⟨v,_,rfl⟩ := Finset.mem_image.mp dp
    have hit := sub ((left i v) ▸ (Finset.mem_filter.mp ep).2)
    exact (Finset.mem_union.mp hit).resolve_right fun hy ↦ by
      obtain ⟨j,_,eq⟩ := Finset.mem_image.mp hy; exact away i j (eq.symm ▸ v.property)
  refine ⟨z, fun i ↦ ⟨?_,?_⟩, fun i s hs ↦ ?_, fun i j ne ↦ (dis i j ne).mono (contained i)
    (contained j), fun s hs ↦ (Finset.card_le_card (Finset.filter_subset_filter _
      (Finset.biUnion_mono (fun i _ ↦ contained i)))).trans (bounds s hs)⟩
  · intro v hv; obtain ⟨j,_,rfl⟩ := Finset.mem_image.mp hv
    exact fresh i (.inr j) (by simp [D])
  · apply Finset.disjoint_left.mpr; intro v hv
    obtain ⟨j,_,rfl⟩ := Finset.mem_image.mp hv; exact away i j
  · obtain ⟨hit,notRoot⟩ := Finset.mem_sdiff.mp hs
    obtain ⟨e,he,rfl⟩ := Finset.mem_image.mp (contained i hit)
    exact real i e he fun sub ↦ notRoot
      ((Finset.image_congr (fun v hv ↦ keep i v (sub hv))).symm ▸ oldRoot i e he sub)

end MathlibExt.Combinatorics.UniversalCycles
