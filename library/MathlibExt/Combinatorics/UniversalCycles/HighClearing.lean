/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Combinatorics.UniversalCycles.LayerIteration
import MathlibExt.Combinatorics.UniversalCycles.HighRoot
import MathlibExt.Combinatorics.UniversalCycles.PhysicalCycleSlice

/-!
# Clearing all multiple-exterior layers with bounded expenditure in the two lowest layers
-/

namespace MathlibExt.Combinatorics.UniversalCycles

private theorem cycle_step (k a : ℕ) (hk : 2 ≤ k) (ha : 0 < a) :
    ∃ d : ℕ, 0 < d ∧ ∀ t > 0, ∃ N : ℕ, ∀ n ≥ N,
      ∀ (S Y : Finset (Fin n)) (j : ℕ) (H : Finset (Finset (Fin n))),
      1 ≤ j → Y ⊆ S → n ≤ a * Y.card → n ≤ a * (Finset.univ \ S).card →
      H ⊆ lowerLayers Finset.univ S k (j + 1) → (∀ s : Finset (Fin n), s.card = k - 1 →
        ((lowerLayers Finset.univ S k (j + 1) \ H).filter (s ⊆ ·)).card ≤ n / d) →
      let top := H.filter fun e ↦ (e \ S).card = j + 1
      ∃ E ⊆ H ∩ lowerLayers Finset.univ S k j, (∀ e ∈ E, ∃ v ∈ e, v ∈ Y) ∧
        HasCyclePartition k (top ∪ E) ∧ ∀ s : Finset (Fin n), s.card = k - 1 →
          (E.filter (s ⊆ ·)).card ≤ n / t := by
  classical
  obtain ⟨b,hb,bulk⟩ := fixed_density_cycle_slice k a (by omega) ha
  let d := max b (4*a*k)
  refine ⟨d,hb.trans_le (le_max_left ..),fun t ht ↦ ?_⟩
  obtain ⟨g,M,hg,patch⟩ := sparse_high_cycle_correction k (4*a) t hk (by omega) ht
  obtain ⟨K,_,pack⟩ := bulk g hg
  refine ⟨max M (max K (4*a*k*(k-1))),?_⟩
  intro n hn S Y j H hj ys shell other sub miss top
  let low := lowerLayers Finset.univ S k j
  let full := lowerLayers Finset.univ S k (j+1)
  let slice := sliceEdges (Finset.univ \ S) k (j+1)
  have profile (e : Finset (Fin n)) : e ∩ (Finset.univ \ S) = e \ S := by ext; simp
  have inside : top ⊆ slice := fun e he ↦ Finset.mem_filter.mpr
    ⟨(Finset.mem_filter.mp (sub (Finset.mem_filter.mp he).1)).1,
      (congrArg Finset.card (profile e)).trans (Finset.mem_filter.mp he).2⟩
  by_cases possible : j+1 ≤ k
  · have holes : slice \ top ⊆ full \ H := by
      intro e he; obtain ⟨es,no⟩ := Finset.mem_sdiff.mp he
      obtain ⟨rank,side⟩ := Finset.mem_filter.mp es; rw [profile] at side
      exact Finset.mem_sdiff.mpr ⟨Finset.mem_filter.mpr ⟨rank,side.le⟩,fun h ↦
        no (Finset.mem_filter.mpr ⟨h,side⟩)⟩
    obtain ⟨P,ps,pp,error⟩ := pack n (by omega) (Finset.univ \ S) (j+1) possible other
      (by simpa using shell.trans (Nat.mul_le_mul_left a (Finset.card_le_card ys))) top inside
      (fun s hs ↦ (Finset.card_le_card (Finset.filter_subset_filter _ holes)).trans
        ((miss s hs).trans (Nat.div_le_div_left (le_max_left ..) hb)))
    let roots := top \ P
    have lower : low ⊆ full := fun e he ↦ Finset.mem_filter.mpr
      ⟨(Finset.mem_filter.mp he).1, (Finset.mem_filter.mp he).2.trans (Nat.le_succ _)⟩
    have shapes (e : Finset (Fin n)) (he : e ∈ roots) : e.card = k ∧ (e \ S).card = j + 1 := by
      obtain ⟨base, level⟩ := Finset.mem_filter.mp (inside (Finset.mem_sdiff.mp he).1)
      rw [profile] at level; exact ⟨(Finset.mem_powersetCard.mp base).2, level⟩
    obtain ⟨E, allowed, fresh, part, cost⟩ := patch n ((le_max_left ..).trans hn) roots (H ∩ low)
      S Y (j + 1) ys (by omega) shapes (fun s hs ↦ by simpa using error s hs)
      (lower_layer_common_supply hk ha S Y ys shell
        ((le_max_right ..).trans ((le_max_right ..).trans hn))
        (le_max_right ..) H (fun s hs ↦ (Finset.card_le_card (Finset.filter_subset_filter _
          (Finset.sdiff_subset_sdiff_left _ lower))).trans (miss s hs)))
    have dis : Disjoint P (roots ∪ E) := Finset.disjoint_left.mpr fun e hp he ↦ by
      rcases Finset.mem_union.mp he with h | h
      · exact (Finset.mem_sdiff.mp h).2 hp
      · exact (fresh e h).1.ne (Finset.mem_filter.mp (ps hp)).2
    have total : P ∪ (roots ∪ E) = top ∪ E := by
      ext e; simp only [roots, Finset.mem_union, Finset.mem_sdiff]; grind
    refine ⟨E, allowed, fun e he ↦ ?_, total ▸ cycle_partition_pair pp part dis, fun s hs ↦ ?_⟩
    · obtain ⟨v, hv⟩ := (fresh e he).2
      exact ⟨v, (Finset.mem_inter.mp hv).1, (Finset.mem_inter.mp hv).2⟩
    · exact (Finset.card_le_card (Finset.filter_subset_filter _ Finset.subset_union_right)).trans
        (cost s hs)
  · have empty : top = ∅ := Finset.eq_empty_iff_forall_notMem.mpr fun e he ↦ by
      have rank := (Finset.mem_powersetCard.mp (Finset.mem_filter.mp (inside he)).1).2
      exact possible ((Finset.mem_filter.mp he).2 ▸ (Finset.card_le_card
        (show e \ S ⊆ e from Finset.sdiff_subset)).trans_eq rank)
    refine ⟨∅,Finset.empty_subset _,by simp,?_,by simp⟩
    rw [empty,Finset.union_empty]; exact ⟨∅,by simp,by simp⟩

/-- **Fixed-density clearing of every multiple-exterior layer.** Fix $k\ge2$ and
$a>0$. There is one positive input denominator $d$ before every output denominator
$t>0$. With at most $n/d$ missing extensions per $(k-1)$-set, a sufficiently large
host admits a packing of actual tight double cycles covering every live edge with at
least two vertices outside $S$. The shell $Y\subseteq S$ and exterior each have size
at least $n/a$. In the zero- and one-exterior layers every spent edge meets $Y$, with
total maximum $(k-1)$-degree at most $n/t$. Original holes in those layers are not
claimed to have been repaired or made identical at different exterior letters.

Source: [S. Glock, F. Joos, D. Kühn and D. Osthus, *Euler tours in hypergraphs*
(arXiv:1808.07720v2, §1.2, Theorem 2, p. 2, target tour problem; here: tight cycles;
fixed-density clearing in descending profiles)][glockJoosKuhnOsthus2020]. -/
public theorem fixed_density_high_clearing (k a : ℕ) (hk : 2 ≤ k) (ha : 0 < a) :
    ∃ d : ℕ, 0 < d ∧ ∀ t > 0, ∃ N : ℕ, ∀ n ≥ N,
      ∀ (S Y : Finset (Fin n)) (H : Finset (Finset (Fin n))),
      Y ⊆ S → n ≤ a * Y.card → n ≤ a * (Finset.univ \ S).card → H ⊆ Finset.univ.powersetCard k →
      (∀ s : Finset (Fin n), s.card = k - 1 →
        ((Finset.univ.powersetCard k \ H).filter (s ⊆ ·)).card ≤ n / d) →
      let base := lowerLayers Finset.univ S k 1
      ∃ P ⊆ H, HasCyclePartition k P ∧ H \ P ⊆ base ∧
        (∀ e ∈ P, e ∈ base → ∃ v ∈ e, v ∈ Y) ∧ ∀ s : Finset (Fin n), s.card = k - 1 →
          ((base ∩ P).filter (s ⊆ ·)).card ≤ n / t := by
  obtain ⟨d,hd,all⟩ := fixed_density_above_cutoff k a 1 (k-1) (fun _ ↦ HasCyclePartition k)
    (fun _ ↦ ⟨∅,by simp,by simp⟩) (fun _ _ _ dis p q ↦ cycle_partition_pair p q dis)
    (cycle_step k a hk ha)
  refine ⟨d,hd,fun t ht ↦ ?_⟩
  obtain ⟨N,result⟩ := all t ht; refine ⟨N,?_⟩
  intro n hn S Y H ys many other sub missing
  have allLayers : lowerLayers Finset.univ S k (1 + (k - 1)) = Finset.univ.powersetCard k :=
    Finset.filter_eq_self.mpr fun e he ↦ (Finset.card_le_card Finset.sdiff_subset).trans
      (by rw [(Finset.mem_powersetCard.mp he).2]; omega)
  exact result n hn S Y H ys many other (allLayers.symm ▸ sub) (allLayers.symm ▸ missing)

end MathlibExt.Combinatorics.UniversalCycles
