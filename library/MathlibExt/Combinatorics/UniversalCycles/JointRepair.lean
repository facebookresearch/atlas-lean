/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Combinatorics.UniversalCycles.PacketIncidence
import Mathlib.Tactic.Ring

/-!
# Simultaneous neutral repairs with joint forward and opposite bounds
-/

namespace MathlibExt.Combinatorics.UniversalCycles

/-- **Simultaneous repairs with a fixed number of supply constraints.** Fix $r,a>0$ and natural
$b$. Some $h$ works before each $t>0$, for which there are $d>0$ and $N$ valid for all $n\ge N$.
Each packet has between one and $b$ signed $r$-roots on $U$ and a tag outside $U$. In each packet
both sign counts become divisible by $r+1$ on adding the same natural $p\le r+1$. Suppose the
tagged root families are disjoint and their union has maximum $r$-degree at most $\lfloor
n/d\rfloor$. For every family of at most $h$ rank-$r$ sets, at least $\lfloor n/a\rfloor$ letters
in $Y\subseteq U$ must give edges of $G$ when inserted in every set. There are common extra faces
per packet, each meeting $Y$ with its cone in $G$. On either side, disjoint paths on $U$
partition the common faces and that side's roots. Tagged families from distinct packets are
disjoint. The maximum $r$-degree of the common cones and the number of owned words containing any
$r$-set among their letters, summed over both sides, are each at most $\lfloor n/t\rfloor$.

Source: [S. Glock, D. Kühn, A. Lo and D. Osthus, *The existence of designs via iterative
absorption: hypergraph $F$-designs for arbitrary $F$* (abstract, design and absorption framework;
here: cover-down; simultaneous neutral repairs with full-word incidence
bounds)][glockKuhnLoOsthus2023]. -/
public theorem neutral_packets_fixed_supply (r b a : ℕ) (hr : 0 < r) (ha : 0 < a) :
    ∃ h : ℕ, ∀ t > 0, ∃ d N : ℕ, 0 < d ∧ ∀ n ≥ N, ∀ (I : Type) [Fintype I] (U Y : Finset (Fin n))
      (G : Finset (Finset (Fin n))) (x : I → Fin n) (R : I → Finset (Finset (Fin n)))
      (side : ∀ i, ↥(R i) → Bool), Y ⊆ U → (∀ i, x i ∉ U) →
      (∀ i, (R i).Nonempty ∧ (R i).card ≤ b ∧ R i ⊆ U.powersetCard r) →
      (∀ i, ∃ p ≤ r + 1, ∀ z, r + 1 ∣ (Finset.univ.filter (side i · = z)).card + p) →
      let L := fun i ↦ (R i).image (insert (x i))
      (∀ i j, i ≠ j → Disjoint (L i) (L j)) → (∀ s : Finset (Fin n), s.card = r →
        ((Finset.univ.biUnion L).filter (s ⊆ ·)).card ≤ n / d) →
      (∀ T : Finset (Finset (Fin n)), T.card ≤ h → (∀ s ∈ T, s.card = r) →
        n / a ≤ (Y.filter fun y ↦ ∀ s ∈ T, insert y s ∈ G).card) →
      ∃ (B : I → Finset (Finset (Fin n))) (C : I → Bool → Finset (Fin (r + (r+1) - 1) ↪ Fin n)),
        (∀ i, (B i).image (insert (x i)) ⊆ G ∧ (∀ e ∈ B i, (e ∩ Y).Nonempty)) ∧
        (∀ i z, (↑(C i z) : Set (Fin (r + (r+1) - 1) ↪ Fin n)).PairwiseDisjoint (pathCopy r (r+1)) ∧
          (C i z).biUnion (pathCopy r (r+1)) = B i ∪
            (Finset.univ.filter (side i · = z)).image Subtype.val ∧
          ∀ w ∈ C i z, Finset.univ.image w ⊆ U) ∧
        (∀ i j, i ≠ j → Disjoint ((B i ∪ R i).image (insert (x i)))
          ((B j ∪ R j).image (insert (x j)))) ∧ ∀ s : Finset (Fin n), s.card = r →
          ((Finset.univ.biUnion fun i ↦ (B i).image (insert (x i))).filter (s ⊆ ·)).card ≤ n / t ∧
          (∑ i, ∑ z, ((C i z).filter fun w : Fin (r + (r + 1) - 1) ↪ Fin n ↦
            s ⊆ Finset.univ.image w).card) ≤ n / t := by
  classical
  obtain ⟨m,hm,repair⟩ := neutral_discrepancy_packet r b hr
  let c := 2 ^ (b*r + m)
  have hc : 0 < c := Nat.pow_pos (by decide)
  obtain ⟨h,go⟩ := relative_cliques_fixed_supply (r+1) b m a (Nat.succ_pos _) ha
  refine ⟨h,fun t ht ↦ ?_⟩
  let scale := (2*c)*t
  have sc : 0 < scale := Nat.mul_pos (by omega) ht
  obtain ⟨d,N,hd,place⟩ := go scale sc
  refine ⟨d,N,hd,?_⟩
  intro n large I fi U Y G x R side yu out shape pad L sep deg supply
  have inner (i) {e} (he : e ∈ R i) := Finset.mem_powersetCard.mp ((shape i).2.2 he)
  have ext (i) {e} (he : e ∈ R i) : x i ∉ e := fun hx ↦ out i ((inner i he).1 hx)
  obtain ⟨z, pools, real, separate, cost⟩ := place n large I L Y G
    (fun i ↦ Finset.card_image_le.trans (shape i).2.1) sep (fun i e he ↦ by
      obtain ⟨l,hl,rfl⟩ := Finset.mem_image.mp he; rw [Finset.card_insert_of_notMem (ext i hl),
        (inner i hl).2]) (by simpa only [Nat.add_sub_cancel] using deg)
    (by simpa only [Nat.add_sub_cancel] using supply)
  let P := fun i ↦ Finset.univ.image (z i)
  let E := fun i ↦ (L i).biUnion fun l ↦ (l ∪ P i).powersetCard (r+1)
  have poolSize (i) : (P i).card = m := by dsimp only [P]; rw [Finset.card_image_of_injective _
    (z i).injective, Finset.card_univ, Fintype.card_fin]
  have free (i) (l : ↥(R i)) : Disjoint l.val (P i) := Finset.disjoint_left.mpr fun y hy py ↦
    Finset.disjoint_left.mp (pools i).2 py (Finset.mem_biUnion.mpr ⟨insert (x i) l.val,
      Finset.mem_image_of_mem _ l.property, Finset.mem_insert_of_mem hy⟩)
  let inst (i : I) : Nonempty ↥(R i) := (shape i).1.to_subtype
  have packet (i : I) := repair n ↥(R i) (by simpa using (shape i).2.1) Subtype.val (side i) (P i)
    Subtype.val_injective (fun l ↦ (inner i l.property).2) (free i) (poolSize i).ge (pad i)
  choose B flags rows using packet
  have chooseRows (i : I) (a : Bool) := rows i a
  simp only [AdmissiblePaths] at chooseRows
  choose C dis cover traced using chooseRows
  have intoU (i) (a) (w) (hw : w ∈ C i a) : Finset.univ.image w ⊆ U := by
    obtain ⟨l,sub⟩ := traced i a w hw
    exact sub.trans (Finset.union_subset (inner i l.property).1 ((pools i).1.trans yu))
  have tagged (i z' w) (hw : w ∈ C i z') (s : Finset (Fin n)) (sz : s.card = r)
      (sub : s ⊆ Finset.univ.image w) : insert (x i) s ∈ E i := by
    obtain ⟨l,trace⟩ := traced i z' w hw
    refine Finset.mem_biUnion.mpr ⟨insert (x i) l.val,Finset.mem_image_of_mem _ l.property,
      Finset.mem_powersetCard.mpr ⟨?_,?_⟩⟩
    · apply Finset.insert_subset (Finset.mem_union_left _ (Finset.mem_insert_self ..))
      exact (sub.trans trace).trans
        (Finset.union_subset_union (Finset.subset_insert ..) Finset.Subset.rfl)
    · rw [Finset.card_insert_of_notMem (fun hx ↦ out i (intoU i z' w hw (sub hx))),sz]
  have roots (i) : L i ⊆ E i := by
    intro l hl; refine Finset.mem_biUnion.mpr ⟨l,hl, Finset.mem_powersetCard.mpr
      ⟨Finset.subset_union_left,?_⟩⟩
    obtain ⟨e,he,rfl⟩ := Finset.mem_image.mp hl
    rw [Finset.card_insert_of_notMem (ext i he),(inner i he).2]
  have extra (i) {s} (hs : s ∈ B i) : insert (x i) s ∈ E i \ L i := by
    have covered := (cover i false).symm ▸ Finset.mem_union_left
      ((Finset.univ.filter (side i · = false)).image Subtype.val) hs
    obtain ⟨w,hw,face⟩ := Finset.mem_biUnion.mp covered
    have sup := (path_window_support w face).1
    refine Finset.mem_sdiff.mpr ⟨tagged i false w hw s (flags i s hs).1 sup, ?_⟩
    intro root
    obtain ⟨y,hy⟩ := (flags i s hs).2
    exact Finset.disjoint_left.mp (pools i).2 (Finset.mem_inter.mp hy).2 (Finset.mem_biUnion.mpr
      ⟨_,root, Finset.mem_insert_of_mem (Finset.mem_inter.mp hy).1⟩)
  have used (i) : (B i).image (insert (x i)) ⊆ E i := by
    intro s hs; obtain ⟨e,he,rfl⟩ := Finset.mem_image.mp hs
    exact (Finset.mem_sdiff.mp (extra i he)).1
  have both (i) : (B i ∪ R i).image (insert (x i)) ⊆ E i := by
    rw [Finset.image_union]; exact Finset.union_subset (used i) (roots i)
  have population (i z') : (C i z').card ≤ c := by
    let S := (R i).biUnion id ∪ P i
    have bound : ((R i).biUnion id).card ≤ b*r := Finset.card_biUnion_le.trans (by
      change (∑ l ∈ R i, l.card) ≤ _
      rw [Finset.sum_congr rfl (fun l hl ↦ (inner i hl).2), Finset.sum_const]
      exact Nat.mul_le_mul_right _ (shape i).2.1)
    have room : S.card ≤ b * r + m :=
      (Finset.card_union_le ..).trans (Nat.add_le_add bound (poolSize i).le)
    exact (disjoint_word_count hr (Nat.succ_pos _) S (C i z') (dis i z') (fun w hw ↦ by
      obtain ⟨l,loc⟩ := traced i z' w hw
      exact loc.trans (Finset.union_subset_union
        (Finset.subset_biUnion_of_mem id l.property) Finset.Subset.rfl)
      )).trans (Nat.pow_le_pow_right (by decide) room)
  refine ⟨B,C,fun i ↦ ⟨?_,fun e he ↦ (flags i e he).2.mono (Finset.inter_subset_inter
    Finset.Subset.rfl (pools i).1)⟩, fun i z' ↦ ⟨dis i z',cover i z',intoU i z'⟩,fun i j ne ↦
      (separate i j ne).mono (both i) (both j), fun s hs ↦ ⟨?_,?_⟩⟩
  · intro s hs; obtain ⟨l,hl,rfl⟩ := Finset.mem_image.mp hs; exact real i (extra i hl)
  · have le : t ≤ scale := Nat.le_mul_of_pos_left _ (by omega)
    exact (Finset.card_le_card (Finset.filter_subset_filter _ (Finset.biUnion_mono
      (fun i _ ↦ used i)))).trans ((cost s (by omega)).trans (Nat.div_le_div_left le ht))
  · have cnt := packet_row_multiplicity E separate C c (n / scale) population s
      (fun w ↦ s ⊆ Finset.univ.image w) (fun i z' w hw sub ↦
        ⟨_,tagged i z' w hw s hs sub, Finset.subset_insert ..⟩) (cost s (by omega))
    apply cnt.trans ((Nat.le_div_iff_mul_le ht).mpr ?_)
    calc
      _ = scale * (n / scale) := by dsimp only [scale]; ac_rfl
      _ ≤ n := Nat.mul_div_le ..

end MathlibExt.Combinatorics.UniversalCycles
