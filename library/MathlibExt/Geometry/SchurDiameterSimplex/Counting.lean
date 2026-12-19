/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Geometry.SchurDiameterSimplex.Intersection
import Mathlib.Combinatorics.Enumerative.DoubleCounting
import Mathlib.Tactic.Linarith

/-!
# Counting diameter simplices

Delete vertices in just one simplex. In the remaining family, either the intersections
have constant size, there is a unit simplex on `d + 1` vertices, or all the simplices
contain a fixed set of `d - 2` vertices. In the last case the two remaining vertices
form an edge, and the replacement lemmas bound every degree by two.
-/

open Finset

namespace EuclideanGeometry.DiameterSimplex

noncomputable section

section FiniteSets

variable {α : Type*} [DecidableEq α] {A B : Finset α}

private lemma same_diff (hc : A.card = B.card) : (A \ B).card = (B \ A).card := by
  have e := card_sdiff_add_card_inter A B
  rw [inter_comm] at e
  have := card_sdiff_add_card_inter B A
  omega

private lemma diff_one (hc : A.card = B.card) (hne : A ≠ B) (h : (A \ B).card ≤ 1) :
    ∃ i ∈ A, ∃ x ∉ A, B = insert x (A.erase i) := by
  have hpos : 0 < (A \ B).card := by
    by_contra! hz
    exact hne (eq_of_subset_of_card_le (sdiff_eq_empty_iff_subset.mp
      (card_eq_zero.mp (Nat.eq_zero_of_le_zero hz))) hc.ge)
  obtain ⟨i, hi⟩ := card_eq_one.mp (show (A \ B).card = 1 by omega)
  obtain ⟨x, hx⟩ := card_eq_one.mp (show (B \ A).card = 1 by rw [← same_diff hc]; omega)
  have hi' := mem_sdiff.mp (show i ∈ A \ B by simp [hi])
  have hx' := mem_sdiff.mp (show x ∈ B \ A by simp [hx])
  refine ⟨i, hi'.1, x, hx'.2, ?_⟩
  ext k
  have hik := Finset.ext_iff.mp hi k
  have hxk := Finset.ext_iff.mp hx k
  simp only [mem_sdiff, mem_singleton, mem_insert, mem_erase] at hik hxk ⊢
  grind

private lemma forced {i j : α} (h : (A \ B).card ≤ 2) (hi : i ∈ A) (hj : j ∈ A)
    (hij : i ≠ j) (hi' : i ∉ B) (hj' : j ∉ B) {k : α} (hk : k ∈ A)
    (hki : k ≠ i) (hkj : k ≠ j) : k ∈ B := by
  by_contra hkb
  exact h.not_gt (two_lt_card.mpr ⟨i, mem_sdiff.mpr ⟨hi, hi'⟩, j, mem_sdiff.mpr ⟨hj, hj'⟩,
    k, mem_sdiff.mpr ⟨hk, hkb⟩, hij, hki.symm, hkj.symm⟩)

/- The characteristic vectors of distinct equal-sized sets with constant
intersection size smaller than their size are linearly independent. -/
private lemma constant_inter {S : Finset α} {F : Finset (Finset α)} {d : ℕ} (hd : 0 < d)
    (hs : ∀ A ∈ F, A ⊆ S) (hc : ∀ A ∈ F, A.card = d)
    (hp : ∀ A ∈ F, ∀ B ∈ F, A ≠ B → (A \ B).card = 2) : F.card ≤ S.card := by
  let v (A : F) (x : S) : ℝ := if (x : α) ∈ (A : Finset α) then 1 else 0
  have hv : LinearIndependent ℝ v := by
    rw [Fintype.linearIndependent_iff]
    intro w hw A
    have hzero : ∑ B : F, w B = 0 := by
      have hsum := congrArg (fun g : S → ℝ => ∑ x : S, g x) hw
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply,
        sum_const_zero] at hsum
      rw [sum_comm] at hsum
      have e (B : F) : ∑ x : S, w B * v B x = w B * d := by
        rw [← mul_sum]
        congr 1
        unfold v
        rw [sum_coe_sort S (fun x => if x ∈ B.val then (1 : ℝ) else 0), sum_boole,
          show S.filter (· ∈ B.val) = B.val by
            ext x; simp only [mem_filter, and_iff_right_iff_imp]; exact fun h => hs _ B.prop h,
          hc _ B.prop]
      simp_rw [e, ← sum_mul] at hsum
      exact (mul_eq_zero.mp hsum).resolve_right (Nat.cast_ne_zero.mpr hd.ne')
    have he (x : α) (hx : x ∈ A.val) : (∑ B : F, w B * if x ∈ B.val then 1 else 0) = 0 := by
      simpa only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, v, Pi.zero_apply] using
        congrFun hw ⟨x, hs _ A.prop hx⟩
    have ht := sum_eq_zero he
    rw [sum_comm] at ht
    have e (B : F) : (∑ x ∈ A.val, w B * if x ∈ B.val then 1 else 0) =
        w B * ((d : ℝ) - 2) + if A = B then 2 * w B else 0 := by
      rw [← mul_sum, sum_boole, show A.val.filter (· ∈ B.val) = A.val ∩ B.val by ext; simp]
      by_cases hab : A = B
      · rw [ite_eq_left hab, hab, inter_self, hc _ B.prop]; ring
      have h := card_sdiff_add_card_inter A.val B.val
      rw [hp _ A.prop _ B.prop (Subtype.coe_injective.ne hab), hc _ A.prop] at h
      have hr : (↑(A.val ∩ B.val).card : ℝ) = d - (2 : ℝ) := by
        have eq : (2 : ℝ) + (A.val ∩ B.val).card = d := by exact_mod_cast h
        linarith
      rw [ite_eq_right hab, add_zero, hr]
    simp_rw [e, sum_add_distrib, ← sum_mul, hzero, zero_mul, zero_add] at ht
    simpa using ht
  simpa [Module.finrank_pi] using hv.fintype_card_le_finrank

end FiniteSets

variable {d : ℕ} {S A B C : Finset (EuclideanSpace ℝ (Fin d))}
  {F : Finset (Finset (EuclideanSpace ℝ (Fin d)))}
  {x y i j : EuclideanSpace ℝ (Fin d)}

local notation "E" => EuclideanSpace ℝ (Fin d)

private structure Family (S : Finset E) (F : Finset (Finset E)) : Prop where
  diam : ∀ x ∈ S, ∀ y ∈ S, dist x y ≤ 1
  sub : ∀ A ∈ F, A ⊆ S
  size : ∀ A ∈ F, A.card = d
  unit : ∀ A ∈ F, (A : Set E).Pairwise fun x y => dist x y = 1

private def Leafless (F : Finset (Finset E)) : Prop :=
  ∀ A ∈ F, ∀ x ∈ A, ∃ B ∈ F, x ∈ B ∧ B ≠ A

private lemma Family.diff (H : Family S F) (ha : A ∈ F) (hb : B ∈ F) :
    (A \ B).card ≤ 2 :=
  card_sdiff_le_two (H.unit B hb) (H.unit A ha) (H.size B hb) (H.size A ha)
    (fun x hx y hy => H.diam x (H.sub A ha hx) y (H.sub B hb hy))

private lemma Family.adj (H : Family S F) (ha : A ∈ F) (hx : x ∈ A) (hy : y ∈ A)
    (hne : x ≠ y) : dist x y = 1 := H.unit A ha hx hy hne

private lemma Family.swap (H : Family S F) (hx : x ∉ A) (h : insert x (A.erase i) ∈ F) :
    ∀ k ∈ A, k ≠ i → dist x k = 1 := by
  intro k hk hki
  exact H.adj h (mem_insert_self _ _) (mem_insert_of_mem (mem_erase.mpr ⟨hki, hk⟩))
    (ne_of_mem_of_not_mem hk hx).symm

private lemma Family.new_vertex (H : Family S F) (h : insert x A ∈ F) : x ∈ S :=
  H.sub _ h (mem_insert_self _ _)

/- If `i` and `x` are nonadjacent alternatives, any other simplex through `i`
can change only one of the remaining vertices. -/
private lemma Family.next (H : Family S F) (hl : Leafless F) (ha : A ∈ F) (hi : i ∈ A)
    (hx : x ∉ A) (hb : insert x (A.erase i) ∈ F) (hix : dist i x ≠ 1) :
    ∃ j ∈ A, ∃ y ∉ A, i ≠ j ∧ insert y (A.erase j) ∈ F := by
  classical
  obtain ⟨C, hc, hci, hne⟩ := hl A ha i hi
  have hcx : x ∉ C := fun h => hix (H.adj hc hci h (ne_of_mem_of_not_mem hi hx))
  have h1 : (A \ C).card ≤ 1 := by
    by_contra! h
    obtain ⟨j, hj, k, hk, hjk⟩ := one_lt_card.mp h
    obtain ⟨hja, hjc⟩ := mem_sdiff.mp hj
    obtain ⟨hka, hkc⟩ := mem_sdiff.mp hk
    have hj' : j ∈ insert x (A.erase i) :=
      mem_insert_of_mem (mem_erase.mpr ⟨(ne_of_mem_of_not_mem hci hjc).symm, hja⟩)
    have hk' : k ∈ insert x (A.erase i) :=
      mem_insert_of_mem (mem_erase.mpr ⟨(ne_of_mem_of_not_mem hci hkc).symm, hka⟩)
    exact hcx (forced (H.diff hb hc) hj' hk' hjk hjc hkc (mem_insert_self _ _)
      (ne_of_mem_of_not_mem hja hx).symm (ne_of_mem_of_not_mem hka hx).symm)
  obtain ⟨j, hj, y, hy, rfl⟩ := diff_one ((H.size _ ha).trans (H.size _ hc).symm) hne.symm h1
  exact ⟨j, hj, y, hy, (mem_erase.mp ((mem_insert.mp hci).resolve_left
    (ne_of_mem_of_not_mem hi hy))).1, hc⟩

private lemma Family.no_middle (H : Family S F) (hl : Leafless F)
    (hi : i ∉ A) (hx : x ∉ A) (hy : y ∉ A) (hix : i ≠ x) (hiy : i ≠ y) (hxy : x ≠ y)
    (ha : insert i A ∈ F) (hb : insert x A ∈ F) (hc : insert y A ∈ F)
    (hlx : dist x i ≤ dist x y) (hly : dist y i ≤ dist x y) : False := by
  classical
  have hiA := mem_insert_self i A
  have hxA : x ∉ insert i A := by simp [hx, hix.symm]
  have hyA : y ∉ insert i A := by simp [hy, hiy.symm]
  have hb' : insert x ((insert i A).erase i) ∈ F := by rwa [erase_insert hi]
  have hc' : insert y ((insert i A).erase i) ∈ F := by rwa [erase_insert hi]
  have hd := H.diam x (H.new_vertex hb) y (H.new_vertex hc)
  have hne : dist i x ≠ 1 := by
    intro e
    have f : dist x y = 1 := le_antisymm hd (by rwa [dist_comm, e] at hlx)
    have hpos : 0 < d := (card_pos.mpr ⟨x, mem_insert_self _ _⟩).trans_eq (H.size _ hb)
    apply hiy
    apply completion_unique hpos (H.size _ hb) (H.unit _ hb) _ _
      (H.diam i (H.new_vertex ha) y (H.new_vertex hc))
    · intro k hk
      rcases mem_insert.mp hk with rfl | h
      · exact e
      · exact H.adj ha hiA (mem_insert_of_mem h) (ne_of_mem_of_not_mem h hi).symm
    · intro k hk
      rcases mem_insert.mp hk with rfl | h
      · rwa [dist_comm]
      · exact H.adj hc (mem_insert_self _ _) (mem_insert_of_mem h) (ne_of_mem_of_not_mem h hy).symm
  obtain ⟨j, hj, z, hz, hij, h⟩ := H.next hl ha hiA hxA hb' hne
  have hzs := H.new_vertex h
  exact no_replacement_of_longest (H.size _ ha) (H.unit _ ha) hiA hj hij hxA hyA hz
    (H.swap hxA hb') (H.swap hyA hc') (H.swap hz h) hlx hly hd
    (H.diam z hzs j (H.sub _ ha hj)) (H.diam x (H.new_vertex hb) z hzs)
    (H.diam y (H.new_vertex hc) z hzs)

private lemma Family.two (H : Family S F) (hl : Leafless F) (A : Finset E)
    (hc : A.card + 1 = d) : (F.filter (A ⊆ ·)).card ≤ 2 := by
  classical
  have ex (B) (hb : B ∈ F.filter (A ⊆ ·)) : ∃ x ∉ A, B = insert x A := by
    obtain ⟨hf, hs⟩ := mem_filter.mp hb
    obtain ⟨x, hx, hx'⟩ := exists_mem_notMem_of_card_lt_card (show A.card < B.card by
      rw [H.size _ hf]; omega)
    exact ⟨x, hx', (eq_of_subset_of_card_le (insert_subset hx hs)
      (by rw [card_insert_of_notMem hx', hc, H.size _ hf])).symm⟩
  by_contra! h
  obtain ⟨B, hb, C, hc', D, hd, hbc, hbd, hcd⟩ := two_lt_card.mp h
  obtain ⟨i, hi, rfl⟩ := ex B hb
  obtain ⟨x, hx, rfl⟩ := ex C hc'
  obtain ⟨y, hy, rfl⟩ := ex D hd
  have hix : i ≠ x := fun e => hbc (e ▸ rfl)
  have hiy : i ≠ y := fun e => hbd (e ▸ rfl)
  have hxy : x ≠ y := fun e => hcd (e ▸ rfl)
  have ha := (mem_filter.mp hb).1
  have hb' := (mem_filter.mp hc').1
  have hc'' := (mem_filter.mp hd).1
  by_cases e : dist x i ≤ dist x y ∧ dist y i ≤ dist x y
  · exact H.no_middle hl hi hx hy hix hiy hxy ha hb' hc'' e.1 e.2
  rcases le_total (dist i x) (dist i y) with hle | hle
  · exact H.no_middle hl hx hi hy hix.symm hxy hiy hb' ha hc'' hle (by
      rw [dist_comm y x]; rw [dist_comm x i, dist_comm y i] at e; grind)
  · exact H.no_middle hl hy hi hx hiy.symm hxy.symm hix hc'' ha hb' hle (by
      rw [dist_comm x i, dist_comm y i] at e; grind)

private lemma Family.core_bound (H : Family S F) (hl : Leafless F) (U : Finset E)
    (hu : U.card + 2 = d) (hs : ∀ A ∈ F, U ⊆ A) : F.card ≤ S.card := by
  classical
  apply le_trans _ (card_le_card (show S \ U ⊆ S from sdiff_subset))
  apply le_of_mul_le_mul_right _ (by decide : 0 < 2)
  apply card_mul_le_card_mul (fun A x => x ∈ A)
  · intro A ha
    have he : bipartiteAbove (fun B x => x ∈ B) (S \ U) A = A \ U := by
      ext x
      simp only [mem_bipartiteAbove, mem_sdiff]
      grind [H.sub A ha]
    rw [he, card_sdiff_of_subset (hs _ ha), H.size _ ha]; omega
  · intro x hx
    refine le_trans (card_le_card ?_) (H.two hl (insert x U) (by
      rw [card_insert_of_notMem (mem_sdiff.mp hx).2]; omega))
    intro A ha
    rw [mem_bipartiteBelow] at ha
    exact mem_filter.mpr ⟨ha.1, insert_subset ha.2 (hs _ ha.1)⟩

/- A full simplex `Q` forces every other simplex to use at most one new vertex.
If a new vertex were used twice, it would complete a facet of `Q` a second way. -/
private lemma Family.full (H : Family S F) (hl : Leafless F) (hd : 3 ≤ d)
    (Q : Finset E) (hq : Q ⊆ S) (hc : Q.card = d + 1)
    (hu : (Q : Set E).Pairwise fun x y => dist x y = 1) : F.card ≤ S.card := by
  classical
  have one (A) (ha : A ∈ F) : (A \ Q).card ≤ 1 := by
    have near (i) (hi : i ∈ Q) : (A \ Q.erase i).card ≤ 2 :=
      card_sdiff_le_two (hu.mono (show (Q.erase i : Set E) ⊆ Q from erase_subset i Q))
        (H.unit _ ha) (by rw [card_erase_of_mem hi, hc]; omega) (H.size _ ha)
        (fun x hx y hy => H.diam _ (H.sub _ ha hx) _ (hq (mem_of_mem_erase hy)))
    obtain ⟨i, hi⟩ := card_pos.mp (show 0 < Q.card by omega)
    have e := card_sdiff_add_card_inter A (Q.erase i)
    obtain ⟨j, hj⟩ := card_pos.mp (show 0 < (A ∩ Q.erase i).card by
      have := near i hi
      rw [H.size _ ha] at e
      omega)
    obtain ⟨hja, hj⟩ := mem_inter.mp hj
    have hjq := mem_of_mem_erase hj
    by_contra! h
    obtain ⟨x, hx, y, hy, hxy⟩ := one_lt_card.mp h
    have hsub : A \ Q ⊆ A \ Q.erase j := sdiff_subset_sdiff (Subset.refl _) (erase_subset _ _)
    exact (near j hjq).not_gt (two_lt_card.mpr ⟨x, hsub hx, y, hsub hy, j,
      mem_sdiff.mpr ⟨hja, notMem_erase j Q⟩, hxy,
      (ne_of_mem_of_not_mem hjq (mem_sdiff.mp hx).2).symm,
      (ne_of_mem_of_not_mem hjq (mem_sdiff.mp hy).2).symm⟩)
  have sub (A) (ha : A ∈ F) : A ⊆ Q := by
    intro x hx
    by_contra hxq
    obtain ⟨B, hb, hx', hne⟩ := hl A ha x hx
    have hs (C) (hm : C ∈ F) (hxm : x ∈ C) : C.erase x ⊆ Q := by
      intro y hy
      by_contra hyq
      exact (ne_of_mem_erase hy) (card_le_one.mp (one C hm) y
        (mem_sdiff.mpr ⟨mem_of_mem_erase hy, hyq⟩) x (mem_sdiff.mpr ⟨hxm, hxq⟩))
    let U := A.erase x ∪ B.erase x
    have hU : U ⊆ Q := union_subset (hs _ ha hx) (hs _ hb hx')
    have hlt : A.erase x ⊂ U := by
      refine ⟨subset_union_left, fun h => hne ?_⟩
      have h' : B.erase x ⊆ A.erase x := Subset.trans subset_union_right h
      have he := eq_of_subset_of_card_le h' (by
        rw [card_erase_of_mem hx, card_erase_of_mem hx', H.size _ ha, H.size _ hb])
      rw [← insert_erase hx', he, insert_erase hx]
    have hsize := card_lt_card hlt
    rw [card_erase_of_mem hx, H.size _ ha] at hsize
    obtain ⟨T, ht, htc⟩ := exists_subset_card_eq (show d ≤ U.card by omega)
    have htq := Subset.trans ht hU
    obtain ⟨u, huq, hut⟩ := exists_mem_notMem_of_card_lt_card (show T.card < Q.card by omega)
    have hxT (j) (hj : j ∈ T) : dist x j = 1 := by
      rcases mem_union.mp (ht hj) with h | h
      · exact H.adj ha hx (mem_of_mem_erase h) (ne_of_mem_erase h).symm
      · exact H.adj hb hx' (mem_of_mem_erase h) (ne_of_mem_erase h).symm
    exact hxq ((completion_unique (by omega) htc (hu.mono (show (T : Set E) ⊆ Q from htq))
      hxT (fun j hj => hu huq (htq hj) (ne_of_mem_of_not_mem hj hut).symm)
      (H.diam x (H.sub _ ha hx) u (hq huq))) ▸ huq)
  have hs : F ⊆ Q.powersetCard d := fun A ha => mem_powersetCard.mpr ⟨sub _ ha, H.size _ ha⟩
  refine (card_le_card hs).trans ?_
  rw [card_powersetCard, hc, Nat.choose_succ_self_right, ← hc]
  exact card_le_card hq

private lemma Family.other (H : Family S F) (hl : Leafless F) (hd : 3 ≤ d)
    (hbig : S.card < F.card) (ha : A ∈ F) (hx : x ∉ A)
    (hb : insert x (A.erase i) ∈ F) : dist i x ≠ 1 := by
  intro e
  apply hbig.not_ge (H.full hl hd (insert x A) (insert_subset (H.new_vertex hb) (H.sub _ ha))
    (by rw [card_insert_of_notMem hx, H.size _ ha]) ?_)
  have h (k) (hk : k ∈ A) : dist x k = 1 := by
    by_cases hki : k = i
    · rwa [hki, dist_comm]
    exact H.swap hx hb k hk hki
  intro u hu v hv huv
  rcases mem_insert.mp hu with rfl | hu' <;> rcases mem_insert.mp hv with rfl | hv'
  · exact (huv rfl).elim
  · exact h _ hv'
  · rw [dist_comm]; exact h _ hu'
  · exact H.adj ha hu' hv' huv

/- Start with two simplices differing in one vertex, `i` versus `x`.
A second simplex at `i` replaces `j` with `y`, and a second one at `x`
must replace the very same `j`: otherwise it misses three vertices of the
simplex through `i, y`. These four simplices force the common core. -/
private lemma Family.common_core (H : Family S F) (hl : Leafless F) (hd : 3 ≤ d)
    (hbig : S.card < F.card) (ha : A ∈ F) (hi : i ∈ A) (hx : x ∉ A)
    (hb : insert x (A.erase i) ∈ F) : False := by
  classical
  let B := insert x (A.erase i)
  have hix := H.other hl hd hbig ha hx hb
  have hxi : dist x i ≠ 1 := by rwa [dist_comm]
  have hxb : x ∈ B := mem_insert_self _ _
  have hib : i ∉ B := by simp [B, ne_of_mem_of_not_mem hi hx]
  have ha' : insert i (B.erase x) ∈ F := by
    simp [B, erase_insert (show x ∉ A.erase i from fun h => hx (mem_of_mem_erase h)),
      insert_erase hi, ha]
  obtain ⟨j, hj, y, hy, hij, hc⟩ := H.next hl ha hi hx hb hix
  obtain ⟨k, hk, z, hz, hxk, he⟩ := H.next hl hb hxb hib ha' hxi
  have hjy := H.other hl hd hbig ha hy hc
  have hxy := dist_ne_one_of_replacements (H.size _ ha) (H.unit _ ha) hi hj hij hx hy
    (H.swap hx hb) (H.swap hy hc) (H.diam _ (H.new_vertex hb) _ (H.sub _ ha hi))
    (H.diam _ (H.new_vertex hc) _ (H.sub _ ha hj))
  have hiz := dist_ne_one_of_replacements (H.size _ hb) (H.unit _ hb) hxb hk hxk hib hz
    (H.swap hib ha') (H.swap hz he) (H.diam _ (H.new_vertex ha') _ (H.sub _ hb hxb))
    (H.diam _ (H.new_vertex he) _ (H.sub _ hb hk))
  have hyx : y ≠ x := by
    intro e
    subst y
    exact hxi (H.swap hx hc i hi hij)
  have hic : i ∈ insert y (A.erase j) := mem_insert_of_mem (mem_erase.mpr ⟨hij, hi⟩)
  have hyc := mem_insert_self y (A.erase j)
  have hxe : x ∈ insert z (B.erase k) := mem_insert_of_mem (mem_erase.mpr ⟨hxk, hxb⟩)
  have hie : i ∉ insert z (B.erase k) := fun h => hix (H.adj he h hxe (ne_of_mem_of_not_mem hi hx))
  have hye : y ∉ insert z (B.erase k) := fun h => hxy (H.adj he hxe h hyx.symm)
  have hka := mem_erase.mp ((mem_insert.mp hk).resolve_left hxk.symm)
  have hkj : k = j := by
    by_contra h
    have hkc : k ∈ insert y (A.erase j) := mem_insert_of_mem (mem_erase.mpr ⟨h, hka.2⟩)
    have hke := forced (H.diff hc he) hic hyc (ne_of_mem_of_not_mem hi hy) hie hye hkc
      hka.1 (ne_of_mem_of_not_mem hka.2 hy)
    exact (notMem_erase k B) ((mem_insert.mp hke).resolve_left (ne_of_mem_of_not_mem hk hz))
  subst k
  apply hbig.not_ge (H.core_bound hl ((A.erase i).erase j) ?_ ?_)
  · rw [card_erase_of_mem (mem_erase.mpr ⟨hij.symm, hj⟩), card_erase_of_mem hi, H.size _ ha]
    omega
  intro T ht u hu
  obtain ⟨huj, hu⟩ := mem_erase.mp hu
  obtain ⟨hui, hua⟩ := mem_erase.mp hu
  by_cases hit : i ∈ T
  · have hxt : x ∉ T := fun h => hix (H.adj ht hit h (ne_of_mem_of_not_mem hi hx))
    have hzt : z ∉ T := by
      intro h
      have hne : i ≠ z := fun e => hie (by rw [e]; exact mem_insert_self _ _)
      exact hiz (H.adj ht hit h hne)
    have hub : u ∈ B := mem_insert_of_mem (mem_erase.mpr ⟨hui, hua⟩)
    have hue : u ∈ insert z (B.erase j) := mem_insert_of_mem (mem_erase.mpr ⟨huj, hub⟩)
    exact forced (H.diff he ht) hxe (mem_insert_self _ _) (ne_of_mem_of_not_mem hxb hz)
      hxt hzt hue (ne_of_mem_of_not_mem hua hx) (ne_of_mem_of_not_mem hub hz)
  by_cases hjt : j ∈ T
  · have hyt : y ∉ T := fun h => hjy (H.adj ht hjt h (ne_of_mem_of_not_mem hj hy))
    exact forced (H.diff hc ht) hic hyc (ne_of_mem_of_not_mem hi hy) hit hyt
      (mem_insert_of_mem (mem_erase.mpr ⟨huj, hua⟩)) hui (ne_of_mem_of_not_mem hua hy)
  exact forced (H.diff ha ht) hi hj hij hit hjt hua hui huj

private lemma Family.bound (H : Family S F) (hd : 0 < d) (hl : Leafless F) :
    F.card ≤ S.card := by
  classical
  by_cases he : d = 1
  · have hs : F ⊆ S.powersetCard 1 := fun A h => mem_powersetCard.mpr
      ⟨H.sub _ h, (H.size _ h).trans he⟩
    simpa using card_le_card hs
  by_cases he' : d = 2
  · exact H.core_bound hl ∅ (by simp [he']) (fun _ _ => empty_subset _)
  by_contra! hbig
  apply hbig.not_ge (constant_inter hd H.sub H.size ?_)
  intro A ha B hb hne
  have h := H.diff ha hb
  by_contra hlt
  obtain ⟨i, hi, x, hx, rfl⟩ := diff_one ((H.size _ ha).trans (H.size _ hb).symm) hne (by omega)
  exact H.common_core hl (by omega) hbig ha hi hx hb

/-- In a set of diameter at most one in positive dimension `d`, any family of
unit simplices on `d` vertices has at most as many members as there are points. -/
public theorem card_le (hd : 0 < d) (hs : ∀ x ∈ S, ∀ y ∈ S, dist x y ≤ 1)
    (hf : ∀ A ∈ F, A ⊆ S) (hc : ∀ A ∈ F, A.card = d)
    (hu : ∀ A ∈ F, (A : Set E).Pairwise fun x y => dist x y = 1) : F.card ≤ S.card := by
  classical
  induction F using Finset.strongInductionOn generalizing S with
  | _ F ih =>
    by_cases hl : Leafless F
    · exact Family.bound ⟨hs, hf, hc, hu⟩ hd hl
    unfold Leafless at hl
    push Not at hl
    obtain ⟨A, ha, x, hx, hunique⟩ := hl
    have sub (B) (hb : B ∈ F.erase A) : B ⊆ S.erase x := by
      intro y hy
      obtain ⟨hba, hb⟩ := mem_erase.mp hb
      exact mem_erase.mpr ⟨fun e => hba (hunique B hb (e ▸ hy)), hf _ hb hy⟩
    have h := ih (F.erase A) (erase_ssubset ha)
      (fun u h v k => hs u (mem_of_mem_erase h) v (mem_of_mem_erase k)) sub
      (fun B hb => hc B (mem_of_mem_erase hb)) (fun B hb => hu B (mem_of_mem_erase hb))
    have := card_erase_add_one ha
    have := card_erase_add_one (hf _ ha hx)
    omega

end

end EuclideanGeometry.DiameterSimplex
