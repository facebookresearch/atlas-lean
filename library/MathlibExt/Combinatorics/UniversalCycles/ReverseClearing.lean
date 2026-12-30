/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Combinatorics.UniversalCycles.HighClearing
import MathlibExt.Combinatorics.UniversalCycles.HighRoot

/-!
# Removing initial one-sided link faces before the multiple-exterior reserve is spent
-/

namespace MathlibExt.Combinatorics.UniversalCycles

/-- **Reverse correction of the one-exterior layer for a prescribed relabeling.**
Fix $k\ge3$ and $a,t>0$. If the exterior of $S$ has at least $n/a$ letters and the
uniform host $G$ on sufficiently many letters misses few enough extensions per
$(k-1)$-set, the following holds for every permutation $p$. An edge-disjoint packing
of tight double cycles removes exactly the one-exterior edges whose image under $p$
is absent. Every auxiliary edge has at least two exterior letters. No wholly inner
edge is spent, and the maximum $(k-1)$-degree of the entire packing is at most $n/t$.
Thus if $p$ interchanges exterior pairs and fixes $S$, their one-exterior links agree
after this packing. The tolerance for this preliminary step may depend on $t$.

Source: [S. Glock, F. Joos, D. Kühn and D. Osthus, *Euler tours in hypergraphs*
(arXiv:1808.07720v2, §1.2, Theorem 2, p. 2, target tour problem; here: tight cycles; reverse
orientation of the correction step)][glockJoosKuhnOsthus2020]. -/
public theorem precondition_one_exterior (k a t : ℕ) (hk : 3 ≤ k) (ha : 0 < a) (ht : 0 < t) :
    ∃ d N : ℕ, 0 < d ∧ ∀ n ≥ N, ∀ (S : Finset (Fin n)) (p : Equiv.Perm (Fin n))
      (G : Finset (Finset (Fin n))), n ≤ a*(Finset.univ \ S).card → G ⊆ Finset.univ.powersetCard k →
      (∀ s : Finset (Fin n), s.card = k-1 → ((Finset.univ.powersetCard k \ G).filter
        (s ⊆ ·)).card ≤ n/d) → ∃ P ⊆ G, HasCyclePartition k P ∧ Disjoint P (S.powersetCard k) ∧
        (∀ e : Finset (Fin n), (e \ S).card = 1 → (e ∈ G \ P ↔ e ∈ G ∧ e.image p ∈ G)) ∧
        ∀ s : Finset (Fin n), s.card = k-1 → (P.filter (s ⊆ ·)).card ≤ n/t := by
  classical
  obtain ⟨g,M,gp,patch⟩ := sparse_high_cycle_correction k (4*a) t (by omega) (by omega) ht
  let d := max g (4*a*k)
  refine ⟨d,max M (4*a*k*(k-1)),gp.trans_le (le_max_left ..),?_⟩
  intro n big S p G outside sub miss
  let X := Finset.univ \ S
  let L := G.filter fun e ↦ (e \ S).card = 1 ∧ e.image p ∉ G
  have split (e : Finset (Fin n)) : (e \ S).card + (e \ X).card = e.card := by
    have eq : e \ X = e ∩ S := by ext; simp [X]
    rw [eq]; exact Finset.card_sdiff_add_card_inter ..
  have rank (e) (he : e ∈ G) := (Finset.mem_powersetCard.mp (sub he)).2
  have shape (e) (he : e ∈ L) : e.card = k ∧ (e \ X).card = k-1 := by
    obtain ⟨live,one,_⟩ := Finset.mem_filter.mp he
    have rk := rank e live; have cnt := split e; omega
  have roots (s : Finset (Fin n)) (hs : s.card = k-1) : (L.filter (s ⊆ ·)).card ≤ n/g := by
    have sr := (Finset.card_image_of_injective s p.injective).trans hs
    apply le_trans _ ((miss (s.image p) sr).trans (Nat.div_le_div_left (le_max_left ..) gp))
    apply Finset.card_le_card_of_injOn (Finset.image p) _ (Finset.image_injective p.injective).injOn
    intro e he; obtain ⟨inL,inc⟩ := Finset.mem_filter.mp he
    obtain ⟨live,_,gone⟩ := Finset.mem_filter.mp inL
    exact Finset.mem_filter.mpr ⟨Finset.mem_sdiff.mpr ⟨Finset.mem_powersetCard.mpr
      ⟨Finset.subset_univ _,(Finset.card_image_of_injective _ p.injective).trans (rank e live)⟩,
      gone⟩,Finset.image_mono _ inc⟩
  let low := lowerLayers Finset.univ X k (k-2)
  obtain ⟨E,legal,fresh,part,cost⟩ := patch n ((le_max_left ..).trans big) L (G ∩ low) X X (k-1)
    Finset.Subset.rfl (by omega) shape roots (fun T num sh ↦ by
      refine lower_layer_common_supply (j := k-2) (d := d) (by omega : 2 ≤ k) ha X X
        Finset.Subset.rfl outside ((le_max_right ..).trans big) (le_max_right ..) G
        (fun s hs ↦ (Finset.card_le_card (Finset.filter_subset_filter _
          (Finset.sdiff_subset_sdiff_left G (Finset.filter_subset _ _)))).trans (miss s hs))
        T num ?_
      intro e he; obtain ⟨sz,level⟩ := sh e he; exact ⟨sz,by omega⟩)
  have high (e) (he : e ∈ E) : 2 ≤ (e \ S).card := by
    have rk := rank e (Finset.mem_inter.mp (legal he)).1; have sum := split e
    have lt := (fresh e he).1; omega
  refine ⟨L ∪ E,Finset.union_subset (Finset.filter_subset ..)
    (legal.trans Finset.inter_subset_left),part,Finset.disjoint_left.mpr (fun e he inside ↦ ?_),
    fun e one ↦ ?_,cost⟩
  · have zero := Finset.sdiff_eq_empty_iff_subset.mpr (Finset.mem_powersetCard.mp inside).1
    rcases Finset.mem_union.mp he with root | aux
    · have ct := (Finset.mem_filter.mp root).2.1; rw [zero] at ct; simp at ct
    · have ct := high e aux; rw [zero] at ct; simp at ct
  · have absent : e ∉ E := fun h ↦ by have h' := high e h; omega
    simp only [L,Finset.mem_sdiff,Finset.mem_union,Finset.mem_filter,one,true_and]; tauto

end MathlibExt.Combinatorics.UniversalCycles
