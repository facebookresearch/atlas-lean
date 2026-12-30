/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Combinatorics.UniversalCycles.TwinLayerTransfer
import MathlibExt.Combinatorics.UniversalCycles.Iteration
import MathlibExt.Combinatorics.UniversalCycles.LinkCapacity
import Mathlib.Tactic.Ring

/-!
# Fixed-density outer preparation of disjoint pairs with a prescribed common density
-/

namespace MathlibExt.Combinatorics.UniversalCycles

private theorem add_holes {V : Type*} [DecidableEq V] (K H P A : Finset (Finset V)) (sub : K ⊆ A)
    (s : Finset V) : ((K \ (H \ P)).filter (s ⊆ ·)).card ≤
      ((A \ H).filter (s ⊆ ·)).card + ((K ∩ P).filter (s ⊆ ·)).card := by
  have inc : K \ (H \ P) ⊆ (A \ H) ∪ (K ∩ P) := by intro e; simp; grind
  have h := Finset.card_le_card (Finset.filter_subset_filter (s ⊆ ·) inc)
  rw [Finset.filter_union] at h; exact h.trans (Finset.card_union_le ..)

private theorem reduce_four {n b v : ℕ} (vp : 0 < v) (le : 4 * v ≤ b) : 4*(n/b) ≤ n/v := by
  apply (Nat.le_div_iff_mul_le vp).mpr
  calc
    _ = (4*v)*(n/b) := by ring
    _ ≤ b*(n/b) := Nat.mul_le_mul_right _ le
    _ ≤ _ := Nat.mul_div_le ..

private theorem read_common {I V : Type*} [Fintype I] [DecidableEq V] (r : ℕ) (hr : 0 < r)
    (U : Finset V) (x : I → V) (H : I → Bool → Finset (Finset V))
    (B : I → Finset (Finset V)) (C : I → Bool → Finset (Fin (r + (r + 1) - 1) ↪ V))
    (card : ∀ i z, r + 1 ∣ (H i z).card) (inU : ∀ i z, H i z ⊆ U.powersetCard r)
    (ok : ∀ i, B i ⊆ H i false ∩ H i true) (rows : ∀ i z,
      (↑(C i z) : Set (Fin (r + (r + 1) - 1) ↪ V)).PairwiseDisjoint (pathCopy r (r + 1)) ∧
      (C i z).biUnion (pathCopy r (r + 1)) = B i ∪ (H i z \ H i (!z))) :
    let K := fun i ↦ (H i false ∩ H i true) \ B i
    (∀ i, K i ⊆ U.powersetCard r ∧ r + 1 ∣ (K i).card) ∧
    (∀ i z, (C i z).biUnion (pathCopy r (r+1)) ⊆ H i z ∧
      H i z \ (C i z).biUnion (pathCopy r (r + 1)) = K i) ∧ ∀ s : Finset V,
      ((Finset.univ.biUnion fun i ↦ (U.powersetCard r \ K i).image (insert (x i))).filter
        (s ⊆ ·)).card ≤ ((Finset.univ.biUnion fun i ↦
          (U.powersetCard r \ (H i false ∩ H i true)).image (insert (x i))).filter (s ⊆ ·)).card +
        ((Finset.univ.biUnion fun i ↦ (B i).image (insert (x i))).filter (s ⊆ ·)).card := by
  classical
  intro K
  have eq (i) (z : Bool) : H i z \ (C i z).biUnion (pathCopy r (r + 1)) = K i := by
    rw [(rows i z).2]; ext e; cases z <;>
      simp only [K,Bool.not_false,Bool.not_true,Finset.mem_sdiff,Finset.mem_inter,Finset.mem_union]
      <;> tauto
  have sub (i) (z : Bool) : (C i z).biUnion (pathCopy r (r+1)) ⊆ H i z := by
    rw [(rows i z).2]; apply Finset.union_subset _ Finset.sdiff_subset
    cases z
    · exact (ok i).trans Finset.inter_subset_left
    · exact (ok i).trans Finset.inter_subset_right
  refine ⟨fun i ↦ ⟨Finset.sdiff_subset.trans (Finset.inter_subset_left.trans (inU i false)),?_⟩,
    fun i z ↦ ⟨sub i z,eq i z⟩,fun s ↦ ?_⟩
  · rw [← eq i false, Finset.card_sdiff_of_subset (sub i false)]
    exact Nat.dvd_sub (card i false) (path_partition_dvd hr ⟨C i false,(rows i false).1,rfl⟩)
  · let raw := Finset.univ.biUnion fun i ↦
        (U.powersetCard r \ (H i false ∩ H i true)).image (insert (x i))
    let pay := Finset.univ.biUnion fun i ↦ (B i).image (insert (x i))
    have inc : (Finset.univ.biUnion fun i ↦ (U.powersetCard r \ K i).image (insert (x i))) ⊆
        raw ∪ pay := by
      intro e he; obtain ⟨i,_,mem⟩ := Finset.mem_biUnion.mp he
      obtain ⟨l,hl,rfl⟩ := Finset.mem_image.mp mem
      by_cases got : l ∈ B i
      · exact Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨i,Finset.mem_univ _,
          Finset.mem_image_of_mem _ got⟩)
      · exact Finset.mem_union_left _ (Finset.mem_biUnion.mpr ⟨i,Finset.mem_univ _,
          Finset.mem_image_of_mem _ (Finset.mem_sdiff.mpr ⟨(Finset.mem_sdiff.mp hl).1,fun z ↦
            (Finset.mem_sdiff.mp hl).2 (Finset.mem_sdiff.mpr ⟨z,got⟩)⟩)⟩)
    have le := Finset.card_le_card (Finset.filter_subset_filter (s ⊆ ·) inc)
    rw [Finset.filter_union] at le; exact le.trans (Finset.card_union_le ..)

/-- **Paired preparation retaining density on the entire low layer.**
Fix $r\ge2$, size factor $a>0$ and desired common-link denominator $v>0$. One input
denominator $d>0$ works before every inner spending denominator $t>0$. Take a divisible
$(r+1)$-graph missing at most $n/d$ edges through any $r$-set, with a shell $Y\subseteq U$
and exterior both of size at least $n/a$. For any disjoint exterior pairs, a packing of
tight double cycles clears all edges with multiple exterior letters. Its wholly inner
expenditure meets $Y$ and has maximum $r$-degree at most $n/t$. In each pair there
are legitimate disjoint forward link words whose removal gives the same divisible
residual on both sheets. Its missing cones at representative tags have maximum degree
at most $n/v$; the full-word incidence of the repairs across all pairs is at most $n/t$.
The preliminary reverse correction may spend one-exterior edges not meeting $Y$.
The whole residual low layer has missing degree at most $n/v$, including at any
unmatched tag; its one-exterior edges are not claimed covered.

Source: [S. Glock, F. Joos, D. Kühn and D. Osthus, *Euler tours in hypergraphs*
(arXiv:1808.07720v2, §1.2, Theorem 2, p. 2, target tour problem; here: cover-down; reverse
correction and fixed-tolerance paired entry)][glockJoosKuhnOsthus2020]. -/
public theorem fixed_density_entry (r a v : ℕ) (hr : 2 ≤ r) (ha : 0 < a) (vp : 0 < v) :
    ∃ d : ℕ, 0 < d ∧ ∀ t > 0, ∃ N : ℕ, ∀ n ≥ N, ∀ (I : Type) [Fintype I] (U Y : Finset (Fin n))
      (G : Finset (Finset (Fin n))) (x : I × Bool ↪ Fin n), Y ⊆ U → n ≤ a*Y.card →
      n ≤ a*(Finset.univ \ U).card → (∀ j, x j ∉ U) → G ⊆ Finset.univ.powersetCard (r + 1) →
      2 * (r + 1) ∣ G.card → (∀ u, r + 1 ∣ (G.filter (u ∈ ·)).card) →
      (∀ s : Finset (Fin n), s.card = r → ((Finset.univ.powersetCard (r+1) \ G).filter
        (s ⊆ ·)).card ≤ n/d) → let base := lowerLayers Finset.univ U (r+1) 1
      ∃ P ⊆ G, HasCyclePartition (r+1) P ∧ G \ P ⊆ base ∧
        (∀ s : Finset (Fin n), s.card = r → ((base \ (G \ P)).filter (s ⊆ ·)).card ≤ n/v) ∧
        (∀ e ∈ U.powersetCard (r+1) ∩ P, (e ∩ Y).Nonempty) ∧
        (∀ s : Finset (Fin n), s.card = r → ((U.powersetCard (r+1) ∩ P).filter (s ⊆ ·)).card ≤
          n/t) ∧ let H := fun i z ↦ vertexLink (G \ P) (x (i,z))
        ∃ (K : I → Finset (Finset (Fin n))) (C : I → Bool → Finset (Fin (r + (r + 1) - 1) ↪ Fin n)),
          (∀ i, K i ⊆ U.powersetCard r ∧ r + 1 ∣ (K i).card) ∧
          (∀ i z, (↑(C i z) : Set (Fin (r + (r + 1) - 1) ↪ Fin n)).PairwiseDisjoint
            (pathCopy r (r + 1)) ∧ (C i z).biUnion (pathCopy r (r+1)) ⊆ H i z ∧
            H i z \ (C i z).biUnion (pathCopy r (r + 1)) = K i ∧ ∀ w ∈ C i z,
              Finset.univ.image w ⊆ U) ∧ ∀ s : Finset (Fin n), s.card = r →
            ((Finset.univ.biUnion fun i ↦ (U.powersetCard r \ K i).image
              (insert (x (i,false)))).filter (s ⊆ ·)).card ≤ n/v ∧
              (∑ i, ∑ z, ((C i z).filter fun w : Fin (r + (r + 1) - 1) ↪ Fin n ↦
                s ⊆ Finset.univ.image w).card) ≤ n/t := by
  classical
  obtain ⟨f,fp,repair⟩ := two_scale_link_equalization r a (by omega) ha
  obtain ⟨h,hp,clear⟩ := fixed_density_high_clearing (r+1) a (by omega) ha
  let b := max h (max (8*f) (8*v))
  have bp := hp.trans_le (le_max_left h (max (8*f) (8*v)))
  obtain ⟨e,M,ep,pre⟩ := precondition_exterior_pairs (r+1) a (2*b) (by omega) ha (by omega)
  let d := max e (2*b)
  refine ⟨d,ep.trans_le (le_max_left ..),fun t tp ↦ ?_⟩
  let z := max (2*v) t
  obtain ⟨g,N,gp,words⟩ := repair z (tp.trans_le (le_max_right ..))
  let u := max b (max (2*g) t)
  obtain ⟨K,cycles⟩ := clear u (bp.trans_le (le_max_left ..))
  refine ⟨max M (max N K),?_⟩
  intro n big I fi U Y G x yu shell outer out sub size deg missing base
  let full := (Finset.univ : Finset (Fin n)).powersetCard (r+1)
  let inner := U.powersetCard (r+1)
  have rank {s : Finset (Fin n)} (hs : s.card = r+1-1) : s.card = r := by omega
  obtain ⟨A,ag,ap,noInner,same,ac⟩ := pre n (by omega) I U x G out outer sub
    (fun s hs ↦ (missing s (rank hs)).trans (Nat.div_le_div_left (le_max_left ..) ep))
  let F := G \ A
  have fs : F ⊆ full := Finset.sdiff_subset.trans sub
  have initial (s : Finset (Fin n)) (hs : s.card = r) : ((full \ F).filter (s ⊆ ·)).card ≤ n/b := by
    have cmp := (add_holes full G A full Finset.Subset.rfl s).trans (Nat.add_le_add
      ((missing s hs).trans (Nat.div_le_div_left (le_max_right ..) (by omega : 0 < 2*b)))
      ((Finset.card_le_card (Finset.filter_subset_filter _ Finset.inter_subset_right)).trans
        (ac s (by omega))))
    exact cmp.trans (split_face_budget bp le_rfl)
  obtain ⟨Q,qf,qp,low,keep,spent⟩ := cycles n (by omega) U Y F yu shell outer fs (fun s hs ↦
    (initial s (rank hs)).trans (Nat.div_le_div_left (le_max_left ..) hp))
  have eq : G \ (A ∪ Q) = F \ Q := by ext; simp only [F,Finset.mem_sdiff,Finset.mem_union]; tauto
  have legal := Finset.union_subset ag (qf.trans Finset.sdiff_subset)
  have apart : Disjoint A Q := Finset.disjoint_left.mpr fun _ aa qq ↦
    (Finset.mem_sdiff.mp (qf qq)).2 aa
  have packed := cycle_partition_pair ap qp apart
  have ib : inner ⊆ base := by
    intro e he; obtain ⟨eu,rk⟩ := Finset.mem_powersetCard.mp he
    exact Finset.mem_filter.mpr ⟨Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _,rk⟩,by
      rw [Finset.sdiff_eq_empty_iff_subset.mpr eu]; simp⟩
  have charge : inner ∩ (A ∪ Q) ⊆ base ∩ Q := by
    intro e he; obtain ⟨ie,used⟩ := Finset.mem_inter.mp he
    exact Finset.mem_inter.mpr ⟨ib ie,(Finset.mem_union.mp used).resolve_left
      (fun h ↦ Finset.disjoint_left.mp noInner h ie)⟩
  have tu : t ≤ u := (le_max_right (2*g) t).trans (le_max_right ..)
  let D := n/b+n/u
  have initial' (s : Finset (Fin n)) (hs : s.card = r) : ((base \ (F \ Q)).filter
      (s ⊆ ·)).card ≤ D := (add_holes base F Q full (Finset.filter_subset ..) s).trans
    (Nat.add_le_add (initial s hs) (spent s (by omega)))
  refine ⟨A ∪ Q,legal,packed,eq.symm ▸ low,fun s hs ↦ ?_,fun e he ↦ ?_,fun s hs ↦ ?_,?_⟩
  · rw [eq]; apply (initial' s hs).trans
    have ub : n/u ≤ n/b := Nat.div_le_div_left (le_max_left ..) bp
    have bv : 4*v ≤ b := by dsimp only [b]; omega
    exact (show D ≤ 4*(n/b) by dsimp only [D]; omega).trans (reduce_four vp bv)
  · obtain ⟨eb,eq'⟩ := Finset.mem_inter.mp (charge he); obtain ⟨y,ey,yy⟩ := keep e eq' eb
    exact ⟨y,Finset.mem_inter.mpr ⟨ey,yy⟩⟩
  · exact (Finset.card_le_card (Finset.filter_subset_filter _ charge)).trans
      ((spent s (by omega)).trans (Nat.div_le_div_left tu tp))
  · rw [eq]; let H := fun i z ↦ vertexLink (F \ Q) (x (i,z))
    obtain ⟨sh,common⟩ := common_defect_after_clearing (r := r) U x out (F \ Q) low initial'
    have direction := directional_loss_after_symmetry U x out F Q same (fun i z ↦ (sh i z).1)
      (fun s hs ↦ spent s (by omega))
    have dv := (divisibility_after_cycle_packing (by omega : 2 ≤ r+1) G (A ∪ Q) legal packed
      size deg).2
    rw [eq] at dv
    have div (i) (z : Bool) : r + 1 ∣ (H i z).card := (sh i z).2.symm ▸ dv _
    have bound : 2*D ≤ 4*(n/b) := by
      have ub : n/u ≤ n/b := Nat.div_le_div_left (le_max_left ..) bp
      dsimp only [D]; omega
    have bf : 4*f ≤ b := by dsimp only [b]; omega
    have bv : 4*(2*v) ≤ b := by dsimp only [b]; omega
    have gu : 2*g ≤ u := (le_max_left _ t).trans (le_max_right ..)
    have dirPay : 2*(n/u) ≤ n/g := (Nat.le_div_iff_mul_le gp).mpr (calc
      _ = (2*g)*(n/u) := by ring
      _ ≤ u*(n/u) := Nat.mul_le_mul_right _ gu
      _ ≤ _ := Nat.mul_div_le ..)
    let tag : I ↪ Fin n := ⟨fun i ↦ x (i,false),fun _ _ h ↦ congrArg Prod.fst (x.injective h)⟩
    obtain ⟨B,C,ok,rows,_,cost⟩ := words n (by omega) I U Y tag H yu shell (fun i ↦ out _)
      (fun i z ↦ ⟨(sh i z).1,div i z⟩) (fun s hs ↦ (common s hs).trans
        (bound.trans (reduce_four fp bf))) (fun s hs ↦ (direction s hs).trans dirPay)
    obtain ⟨ret,part,holes⟩ := read_common r (by omega) U tag H B C div (fun i z ↦ (sh i z).1)
      (fun i ↦ (ok i).1) (fun i z ↦ ⟨(rows i z).1,(rows i z).2.1⟩)
    refine ⟨_,C,ret,fun i z ↦ ⟨(rows i z).1,(part i z).1,(part i z).2,(rows i z).2.2⟩,
      fun s hs ↦ ⟨(holes s).trans ?_,
        (cost s hs).2.trans (Nat.div_le_div_left (le_max_right ..) tp)⟩⟩
    exact (Nat.add_le_add ((common s hs).trans (bound.trans (reduce_four (by omega) bv)))
      (cost s hs).1).trans (split_face_budget vp (le_max_left ..))

end MathlibExt.Combinatorics.UniversalCycles
