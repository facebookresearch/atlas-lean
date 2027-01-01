/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.ComputationalBiology.TBRKernelCorridorPieces

/-!
# Counting pieces on a reversed pair

A part crossing the far boundary and meeting the near side forces each missing interior
leaf to be alone. It cannot keep both interior leaves. The only possible second crossing
forces both of them to be alone, which covers the extra split.
-/

@[expose] public section

namespace WantedExt.Biology.TBRKernelWanted.Kernel

open MathlibExt.Biology.Phylogenetics.UnrootedTreeCount
open Cslib.Bioinformatics.Phylogenetics.Splits
open MetaMathlibExt.Complexity.NPComplete.TBRDistance
open WantedExt.Biology.ComputationalBiology.TBRAgreementForestWanted

variable {X : Type} [Fintype X] [DecidableEq X] {T T' : UnrootedBinaryTree X}
  {x d w v a b : X} {A B D E K L R M N : Finset X} {P : Finset (Finset X)}

theorem Corridor.middle_edge (h : Corridor T x d w v L R) :
    ∃ Z ∈ edgeSplits T, d ∈ Z ∧ w ∉ Z ∧ L ⊆ Z ∧ ∀ z ∈ R, z ≠ x → z ∉ Z := by
  obtain ⟨Z, hz, hs⟩ := h.middle
  have hd : d ∈ Z := (hs d h.xd.symm).mpr (by simp)
  have hw : w ∉ Z := fun he => (show w ∉ insert d L by simp [h.dw.symm, h.wL])
    ((hs w h.xw.symm).mp he)
  refine ⟨Z, hz.mem hd hw, hd, hw, ?_, ?_⟩
  · intro z hL
    exact (hs z (fun e => h.xdL (e ▸ hL))).mpr (Finset.mem_insert_of_mem hL)
  · intro z hR hne he
    exact Finset.disjoint_right.mp h.disj hR ((Finset.mem_insert.mp ((hs z hne).mp he)).resolve_left
      (fun e => h.dR (e ▸ hR)))

theorem Corridor.one_missing (h : Corridor T x d w v L R) (h' : Corridor T' x w d v M N)
    (hag : PairsAgree T T' B) (hx : x ∉ B) (ha : a ∈ B) (har : a ∈ R) (han : a ∈ N)
    (hm : (B ∩ M).Nonempty) : d ∉ B ∨ w ∉ B := by
  by_contra! hc
  obtain ⟨y, hy⟩ := hm
  rw [Finset.mem_inter] at hy
  have hax : a ≠ x := fun e => hx (e ▸ ha)
  have hyx : y ≠ x := fun e => hx (e ▸ hy.1)
  have hyd : y ≠ d := fun e => h'.wL (e ▸ hy.2)
  have hyw : y ≠ w := fun e => h'.dL (e ▸ hy.2)
  obtain ⟨U, hu, hdu, hwu, hlu, hru⟩ := h.middle_edge
  obtain ⟨V, hv, hwv, hdv, hmv, hnv⟩ := h'.middle_edge
  rcases h.cover y hyx hyd hyw with h₁ | h₁
  · exact hag.not_four hu hv (hlu h₁) (hmv hy.2) hdu hdv hwu hwv (hru a har hax)
      (hnv a han hax) hy.1 hc.1 hc.2 ha
  · exact hag.not_four (h.far.mem har h.dR) hv h₁ (hmv hy.2) har (hnv a han hax)
      h.wR hwv h.dR hdv hy.1 ha hc.2 hc.1

theorem Corridor.alone (h : Corridor T x d w v L R) (hp : IsForestFamilyOff T T' x P)
    (hb : B ∈ P) (hl : (B ∩ L).Nonempty) (hr : (B ∩ R).Nonempty)
    (hy : a = d ∨ a = w) (ha : a ∉ B) : {a} ∈ P := by
  obtain ⟨u, hu⟩ := hl
  obtain ⟨z, hz⟩ := hr
  rw [Finset.mem_inter] at hu hz
  have hax : a ≠ x := hy.elim (fun e => e.symm ▸ h.xd.symm) (fun e => e.symm ▸ h.xw.symm)
  have haL : a ∉ L := hy.elim (fun e => e.symm ▸ h.dL) (fun e => e.symm ▸ h.wL)
  have haR : a ∉ R := hy.elim (fun e => e.symm ▸ h.dR) (fun e => e.symm ▸ h.wR)
  obtain ⟨D, hd, haD⟩ := hp.cover a hax
  obtain ⟨E, he, hi, ho⟩ := (hp.sep D hd B hb (fun e => ha (e ▸ haD))).1
  have hux := Finset.mem_compl.mp (ho hu.1)
  have hzx := Finset.mem_compl.mp (ho hz.1)
  obtain ⟨U, hU, hdU, hwU, hlU, hrU⟩ := h.middle_edge
  have hzu := hrU z hz.2 (fun e => hp.notMem B hb (e ▸ hz.1))
  have heq : D ⊆ {a} := by
    intro p hpD
    have hpx : p ≠ x := fun e => hp.notMem D hd (e ▸ hpD)
    have hpE := hi hpD
    rw [Finset.mem_singleton]
    by_cases hpd : p = d
    · rcases hy with rfl | rfl
      · exact hpd
      · exact (not_four he hU hpE (hpd.symm ▸ hdU) (hi haD) hwU hux (hlU hu.2) hzx hzu).elim
    by_cases hpw : p = w
    · rcases hy with rfl | rfl
      · exact (not_four he hU (hi haD) hdU hpE (hpw.symm ▸ hwU) hux (hlU hu.2) hzx hzu).elim
      · exact hpw
    rcases h.cover p hpx hpd hpw with h₁ | h₁
    · exact (not_four he h.near hpE h₁ (hi haD) haL hux hu.2 hzx
        (Finset.disjoint_right.mp h.disj hz.2)).elim
    · exact (not_four he (h.far.mem hz.2 haR) hpE h₁ (hi haD) haR hzx hz.2 hux
        (Finset.disjoint_left.mp h.disj hu.2)).elim
  exact Finset.Subset.antisymm heq (Finset.singleton_subset_iff.mpr haD) ▸ hd

theorem Corridor.anchor_bound (h : Corridor T x d w v L R) (h' : Corridor T' x w d v M N)
    (hp : IsForestFamilyOff T T' x P) (hb : B ∈ P) (ha : a ∈ B) (har : a ∈ R) (han : a ∈ N)
    (hbn : ∀ z ∈ B, z ∈ N → z ∈ R) :
    zoneCount L R M N B ≤ 1 + (P.filter (· ⊆ ({d, w} : Finset X))).card := by
  have hs : ChainCond T L := fun _ _ => h.near
  have hs' : ChainCond T' M := fun _ _ => h'.near
  have hr : (B ∩ R).Nonempty := ⟨a, Finset.mem_inter.mpr ⟨ha, har⟩⟩
  have hn : (B ∩ N).Nonempty := ⟨a, Finset.mem_inter.mpr ⟨ha, han⟩⟩
  by_cases hm : (B ∩ M).Nonempty
  · have hx := hp.notMem B hb
    have hag := hp.agree B hb
    have hmiss := h.one_missing h' hag hx ha har han hm
    have hsave : ∀ z ∈ ({d, w} : Finset X), z ∉ B →
        {z} ∈ P.filter (· ⊆ ({d, w} : Finset X)) := by
      intro z hz hzB
      have he : z = w ∨ z = d := by simpa [or_comm] using hz
      exact Finset.mem_filter.mpr
        ⟨h'.alone hp.flip hb hm hn he hzB, Finset.singleton_subset_iff.mpr hz⟩
    by_cases hd : d ∈ B
    · have hh := zoneCount_le_two_of_mem hag hd h.dL h.dR h'.wL h'.wR h.disj h'.disj
        hs.separate h.far.separate hs'.separate h'.far.separate
      have := Finset.card_pos.mpr ⟨_, hsave w (by simp) (hmiss.resolve_left (not_not.mpr hd))⟩
      omega
    by_cases hw : w ∈ B
    · have hh := zoneCount_le_two_of_mem hag hw h.wL h.wR h'.dL h'.dR h.disj h'.disj
        hs.separate h.far.separate hs'.separate h'.far.separate
      have := Finset.card_pos.mpr ⟨_, hsave d (by simp) hd⟩
      omega
    have hh := zoneCount_le_three hag h.disj h'.disj hs.separate hs'.separate
    have := Finset.one_lt_card_iff.mpr ⟨{d}, {w}, hsave d (by simp) hd, hsave w (by simp) hw,
      fun he => h.dw (Finset.singleton_inj.mp he)⟩
    omega
  · refine (zoneCount_le_one ?_ (fun he => hm he.1)).trans (by omega)
    rintro ⟨⟨z, hz⟩, _⟩
    rw [Finset.mem_inter] at hz
    rcases h'.cover z (fun e => h.xdL (e ▸ hz.2)) (fun e => h.wL (e ▸ hz.2))
      (fun e => h.dL (e ▸ hz.2)) with hz' | hz'
    · exact hm ⟨z, Finset.mem_inter.mpr ⟨hz.1, hz'⟩⟩
    · exact Finset.disjoint_left.mp h.disj hz.2 (hbn z hz.1 hz')

theorem Corridor.piece_count (h : Corridor T x d w v L R) (h' : Corridor T' x w d v M N)
    (hp : IsForestFamilyOff T T' x P) (hb : B ∈ P) (ha : a ∈ B) (har : a ∈ R) (han : a ∈ N)
    (hbn : ∀ z ∈ B, z ∈ N → z ∈ R) (hc : Across N B) :
    P.sum (zoneCount L R M N) ≤ P.card := by
  classical
  let Q := P.erase B
  let sub := fun D : Finset X => D ⊆ ({d, w} : Finset X)
  let cross := fun D : Finset X => (D ∩ L).Nonempty ∧ (D ∩ R).Nonempty
  have hsub : ¬ sub B := by
    intro he
    have ht := he ha
    rcases Finset.mem_insert.mp ht with e | e
    · exact h.dR (e ▸ har)
    · exact h.wR (Finset.mem_singleton.mp e ▸ har)
  have hident : Q.filter sub = P.filter sub := by
    ext A
    simp only [Q, Finset.mem_filter, Finset.mem_erase]
    exact ⟨fun he => ⟨he.1.2, he.2⟩, fun he => ⟨⟨fun e => hsub (e ▸ he.2), he.1⟩, he.2⟩⟩
  have hcross : ∀ D, cross D → Across R D := by
    rintro D ⟨⟨z, hz⟩, hm⟩
    rw [Finset.mem_inter] at hz
    exact ⟨hm, fun he => Finset.disjoint_left.mp h.disj hz.2 (he hz.1)⟩
  have hfar := h.far.mem har h.dR
  have hother : ∀ D ∈ Q, ¬ ((D ∩ M).Nonempty ∧ (D ∩ N).Nonempty) := by
    intro D hd he
    obtain ⟨hne, hD⟩ := Finset.mem_erase.mp hd
    obtain ⟨⟨z, hz⟩, hn⟩ := he
    rw [Finset.mem_inter] at hz
    exact (hp.sep D hD B hb hne).2.not_across (h'.far.mem han h'.dR)
      ⟨hn, fun h₀ => Finset.disjoint_left.mp h'.disj hz.2 (h₀ hz.1)⟩ hc
  have hsum : Q.sum (zoneCount L R M N) + (Q.filter sub).card ≤ Q.card + (Q.filter cross).card := by
    rw [Finset.card_filter, Finset.card_filter, ← Finset.sum_add_distrib,
      Finset.card_eq_sum_ones (s := Q), ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun D hd => ?_
    by_cases hs : sub D
    · have h₁ : Disjoint D L := Finset.disjoint_left.mpr fun z hz hm => by
        rcases Finset.mem_insert.mp (hs hz) with e | e
        · exact h.dL (e ▸ hm)
        · exact h.wL (Finset.mem_singleton.mp e ▸ hm)
      have h₂ : Disjoint D R := Finset.disjoint_left.mpr fun z hz hm => by
        rcases Finset.mem_insert.mp (hs hz) with e | e
        · exact h.dR (e ▸ hm)
        · exact h.wR (Finset.mem_singleton.mp e ▸ hm)
      rw [zoneCount_eq_zero h₁ h₂, ite_eq_left hs]
      omega
    rw [ite_eq_right hs, add_zero]
    by_cases hh : cross D
    · rw [ite_eq_left hh]
      exact zoneCount_le_two_right (hother D hd)
    · rw [ite_eq_right hh, add_zero]
      exact zoneCount_le_one hh (hother D hd)
  have hrow : (Q.filter cross).card ≤ 1 := by
    refine Finset.card_le_one.mpr fun D hd E he => ?_
    obtain ⟨hd, hD⟩ := Finset.mem_filter.mp hd
    obtain ⟨he, hE⟩ := Finset.mem_filter.mp he
    by_contra hne
    exact (hp.sep D (Finset.mem_of_mem_erase hd) E (Finset.mem_of_mem_erase he) hne).1.not_across
      hfar (hcross D hD) (hcross E hE)
  have hbound : zoneCount L R M N B + (Q.filter cross).card ≤ 1 + (P.filter sub).card := by
    rcases (Q.filter cross).eq_empty_or_nonempty with he | ⟨D, hd⟩
    · rw [he, Finset.card_empty, add_zero]
      exact h.anchor_bound h' hp hb ha har han hbn
    obtain ⟨hd, hD⟩ := Finset.mem_filter.mp hd
    obtain ⟨hne, hd⟩ := Finset.mem_erase.mp hd
    have hBR : B ⊆ R := by_contra fun he => (hp.sep D hd B hb hne).1.not_across hfar
      (hcross D hD) ⟨⟨a, Finset.mem_inter.mpr ⟨ha, har⟩⟩, he⟩
    have h₁ : d ∉ B := fun hh => h.dR (hBR hh)
    have h₂ : w ∉ B := fun hh => h.wR (hBR hh)
    obtain ⟨z, hz, hzn⟩ := Finset.not_subset.mp hc.2
    have hzM := (h'.cover z (fun e => hp.notMem B hb (e ▸ hz)) (fun e => h₂ (e ▸ hz))
      (fun e => h₁ (e ▸ hz))).resolve_right hzn
    have hm : (B ∩ M).Nonempty := ⟨z, Finset.mem_inter.mpr ⟨hz, hzM⟩⟩
    have hn : (B ∩ N).Nonempty := ⟨a, Finset.mem_inter.mpr ⟨ha, han⟩⟩
    have hdP := h'.alone hp.flip hb hm hn (.inr rfl) h₁
    have hwP := h'.alone hp.flip hb hm hn (.inl rfl) h₂
    have hs : 1 < (P.filter sub).card := Finset.one_lt_card_iff.mpr
      ⟨{d}, {w}, Finset.mem_filter.mpr ⟨hdP, by simp [sub]⟩,
        Finset.mem_filter.mpr ⟨hwP, by simp [sub]⟩, fun e => h.dw (Finset.singleton_inj.mp e)⟩
    have he : zoneCount L R M N B ≤ 2 := by
      apply zoneCount_le_two_left
      rintro ⟨⟨y, hy⟩, -⟩
      rw [Finset.mem_inter] at hy
      exact Finset.disjoint_left.mp h.disj hy.2 (hBR hy.1)
    omega
  rw [hident] at hsum
  have hcard : Q.card + 1 = P.card := Finset.card_erase_add_one hb
  rw [← Finset.sum_erase_add P _ hb]
  change Q.sum (zoneCount L R M N) + _ ≤ _
  omega

theorem Corridor.block {V : UnrootedBinaryTree X} (h : Corridor T x d w v L R)
    (h' : Corridor T' x w d v M N) (hp : IsForestFamilyOff T T' x P)
    (hg : PairGate V T' Nᶜ a b) (hx : x ∈ Nᶜ) (ha : a ∈ R) (hb : b ∈ R)
    (htv : RefinesOff T V x) (hvt : RefinesOff V T x) : Uncross T T' x P Nᶜ := by
  by_contra hn
  have hnv : ¬ Uncross V T' x P Nᶜ := by
    rintro ⟨Q, hq, hc, hm⟩
    exact hn ⟨Q, hvt.family htv hq, hc, hm⟩
  obtain ⟨B, hB, hcr, haB, _, hsub⟩ := hg.obstruction (htv.family hvt hp) hx hnv
  apply hn
  refine h.regroup h' hp (h.piece_count h' hp hB haB ha (by simpa using hg.ha) ?_ ?_)
  · intro z hz hzN
    rcases Finset.mem_insert.mp (hsub hz) with rfl | hh
    · exact hb
    rcases Finset.mem_insert.mp hh with rfl | he
    · exact ha
    · exact (Finset.mem_compl.mp he hzN).elim
  · simpa using hcr.compl

end WantedExt.Biology.TBRKernelWanted.Kernel
