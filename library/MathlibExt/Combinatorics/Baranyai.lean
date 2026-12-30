/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Data.Finset.Powerset
public import Mathlib.Data.Fintype.Fin
import Mathlib.Algebra.GroupWithZero.Divisibility
import Mathlib.Algebra.GroupWithZero.Nat
import Mathlib.Data.Fintype.Card
import Mathlib.Combinatorics.Hall.Basic
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Fintype.BigOperators

@[expose] public section

namespace MetaMathlibExt

section

/-- Count of positions `(i, j)` with `A i j = S`. -/
private def baranyai_cnt {n L a : ℕ} (A : Fin L → Fin a → Finset (Fin n))
    (S : Finset (Fin n)) : ℕ :=
  (Finset.univ.filter (fun p : Fin L × Fin a => A p.1 p.2 = S)).card

/-- The strengthened induction hypothesis: `L` partial classes over `U`. -/
private def baranyai_Good (n k L a : ℕ) (U : Finset (Fin n))
    (A : Fin L → Fin a → Finset (Fin n)) : Prop :=
  (∀ i j, A i j ⊆ U) ∧
  (∀ i j j', j ≠ j' → Disjoint (A i j) (A i j')) ∧
  (∀ i, Finset.univ.biUnion (A i) = U) ∧
  (∀ i j, (A i j).card ≤ k) ∧
  (∀ S ⊆ U, S.card ≤ k → baranyai_cnt A S = (n - U.card).choose (k - S.card))

/-- Insert `x` into the chosen block of each class. -/
private def baranyai_extend {n L a : ℕ} (A : Fin L → Fin a → Finset (Fin n))
    (J : Fin L → Fin a) (x : Fin n) : Fin L → Fin a → Finset (Fin n) :=
  fun i j => if j = J i then insert x (A i j) else A i j

private theorem baranyai_exists_dims (n h : ℕ) (hd : h ∣ n) :
    ∃ L a : ℕ, a * h = n ∧ L * a = n.choose h := by
  by_cases hh : h = 0
  · subst h
    obtain rfl := Nat.eq_zero_of_zero_dvd hd
    exact ⟨1, 1, by simp, by simp⟩
  obtain ⟨a, rfl⟩ := dvd_iff_exists_eq_mul_left.mp hd
  refine ⟨(a * h - 1).choose (h - 1), a, rfl, ?_⟩
  rw [Nat.choose_mul_right hh, mul_comm]

private theorem baranyai_choose_mul (d r : ℕ) (hd : 0 < d) (hr : 0 < r) :
    r * d.choose r = d * (d - 1).choose (r - 1) := by
  rw [mul_comm r]
  simpa only [Nat.sub_add_cancel hd, Nat.sub_add_cancel hr] using
    (Nat.add_one_mul_choose_eq (d - 1) (r - 1)).symm

private theorem baranyai_good_empty (n k L a : ℕ) (HLa : L * a = n.choose k) :
    baranyai_Good n k L a ∅ (fun _ _ => ∅) := by
  have hempty : (Finset.univ.biUnion fun _ : Fin a => (∅ : Finset (Fin n))) = ∅ := by
    ext
    simp
  simp [baranyai_Good, baranyai_cnt, hempty, HLa]

private theorem baranyai_rowSum {n k L a : ℕ} {U : Finset (Fin n)}
    {A : Fin L → Fin a → Finset (Fin n)}
    (hG : baranyai_Good n k L a U A) (Hak : a * k = n) (i : Fin L) :
    ∑ j : Fin a, (k - (A i j).card) = n - U.card := by
  obtain ⟨_, hdisj, hcover, hcard, _⟩ := hG
  have hd : (↑(Finset.univ : Finset (Fin a)) : Set (Fin a)).PairwiseDisjoint (A i) :=
    fun j _ j' _ => hdisj i j j'
  rw [Finset.sum_tsub_distrib _ (fun j _ => hcard i j), ← Finset.card_biUnion hd, hcover i]
  simp [Hak]

private theorem baranyai_fiberSum {n k L a : ℕ} {U : Finset (Fin n)}
    {A : Fin L → Fin a → Finset (Fin n)}
    (hG : baranyai_Good n k L a U A) (hlt : U.card < n)
    (N : Finset (Finset (Fin n)))
    (hN : ∀ S ∈ N, S ⊆ U ∧ S.card < k) :
    (n - U.card) * ∑ S ∈ N, (n - U.card - 1).choose (k - S.card - 1) =
      ∑ p ∈ Finset.univ.filter (fun p : Fin L × Fin a => A p.1 p.2 ∈ N),
        (k - (A p.1 p.2).card) := by
  rw [Finset.mul_sum, ← Finset.sum_fiberwise_eq_sum_filter' Finset.univ N
    (fun p : Fin L × Fin a => A p.1 p.2) (fun S => k - S.card)]
  refine Finset.sum_congr rfl fun S hS => ?_
  obtain ⟨hSU, hSk⟩ := hN S hS
  rw [Finset.sum_const, Nat.nsmul_eq_mul]
  change _ = baranyai_cnt A S * (k - S.card)
  obtain ⟨_, _, _, _, hcnt⟩ := hG
  rw [hcnt S hSU hSk.le, mul_comm _ (k - S.card),
    baranyai_choose_mul _ _ (Nat.sub_pos_of_lt hlt) (Nat.sub_pos_of_lt hSk)]

/-- For a configuration satisfying `baranyai_Good n k L a U A` with `a * k = n`, the total
deficiency `k - (A i j).card` over all positions `(i, j)` with `i ∈ s` equals
`s.card * (n - U.card)`. -/
private theorem baranyai_deficiency_sum {n k L a : ℕ} {U : Finset (Fin n)}
    {A : Fin L → Fin a → Finset (Fin n)}
    (hG : baranyai_Good n k L a U A) (Hak : a * k = n) (s : Finset (Fin L)) :
    ∑ p ∈ s ×ˢ (Finset.univ : Finset (Fin a)), (k - (A p.1 p.2).card) =
      s.card * (n - U.card) := by
  rw [Finset.sum_product, Finset.sum_congr rfl (fun i _ => baranyai_rowSum hG Hak i)]
  exact Finset.sum_const_nat (fun i _ => rfl)

private theorem baranyai_hall_condition {n k L a : ℕ} {U : Finset (Fin n)}
    {A : Fin L → Fin a → Finset (Fin n)}
    (hG : baranyai_Good n k L a U A) (Hak : a * k = n) (hlt : U.card < n)
    (s : Finset (Fin L)) :
    s.card ≤
      ∑ S ∈ s.biUnion
        (fun i : Fin L => (Finset.univ.image (A i)).filter (fun S => S.card < k)),
        (n - U.card - 1).choose (k - S.card - 1) := by
  have hN : ∀ S ∈ s.biUnion
      (fun i => (Finset.univ.image (A i)).filter (fun S => S.card < k)),
      S ⊆ U ∧ S.card < k := by
    simp only [Finset.mem_biUnion, Finset.mem_filter, Finset.mem_image]
    rintro S ⟨i, _, ⟨j, _, rfl⟩, hltS⟩
    exact ⟨hG.1 i j, hltS⟩
  apply Nat.le_of_mul_le_mul_left _ (Nat.sub_pos_of_lt hlt)
  rw [mul_comm _ s.card, ← baranyai_deficiency_sum hG Hak, baranyai_fiberSum hG hlt _ hN]
  apply Finset.sum_le_sum_of_ne_zero
  rintro ⟨i, j⟩ hp hne
  rw [Finset.mem_filter_univ, Finset.mem_biUnion]
  refine ⟨i, (Finset.mem_product.mp hp).1, Finset.mem_filter.mpr
    ⟨Finset.mem_image_of_mem _ (Finset.mem_univ j), ?_⟩⟩
  exact Nat.sub_pos_iff_lt.mp (Nat.pos_of_ne_zero hne)

private theorem baranyai_total {n k L a : ℕ} {U : Finset (Fin n)}
    {A : Fin L → Fin a → Finset (Fin n)}
    (hG : baranyai_Good n k L a U A) (Hak : a * k = n) (hlt : U.card < n) :
    ∑ S ∈ U.powerset.filter (fun S => S.card < k),
      (n - U.card - 1).choose (k - S.card - 1) = L := by
  apply Nat.eq_of_mul_eq_mul_left (Nat.sub_pos_of_lt hlt)
  rw [baranyai_fiberSum hG hlt _ (by simp), Finset.sum_filter_of_ne,
    ← Finset.univ_product_univ, baranyai_deficiency_sum hG Hak, Finset.card_fin, mul_comm]
  intro p _ hne
  exact Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (hG.1 _ _), by omega⟩

private theorem baranyai_card_slots (n : ℕ) (c : Finset (Fin n) → ℕ)
    (N : Finset (Finset (Fin n))) :
    (N.biUnion (fun S => ({S} : Finset (Finset (Fin n))) ×ˢ Finset.range (c S))).card =
      ∑ S ∈ N, c S := by
  rw [Finset.card_biUnion]
  · simp
  · intro S _ T _ hne
    exact Finset.disjoint_product.mpr (.inl (Finset.disjoint_singleton.mpr hne))

private theorem baranyai_choice {n k L a : ℕ} {U : Finset (Fin n)}
    {A : Fin L → Fin a → Finset (Fin n)}
    (hG : baranyai_Good n k L a U A) (Hak : a * k = n) (hlt : U.card < n) :
    ∃ J : Fin L → Fin a, (∀ i, (A i (J i)).card < k) ∧
      ∀ S ⊆ U, S.card < k →
        (Finset.univ.filter (fun i : Fin L => A i (J i) = S)).card =
          (n - U.card - 1).choose (k - S.card - 1) := by
  have hHallCond : ∀ s : Finset (Fin L), s.card ≤ (s.biUnion (fun i : Fin L =>
      ((Finset.univ.image (A i)).filter (fun S => S.card < k)).biUnion
        (fun S => ({S} : Finset (Finset (Fin n))) ×ˢ
          Finset.range ((n - U.card - 1).choose (k - S.card - 1))))).card := by
    intro s
    rw [← Finset.biUnion_biUnion, baranyai_card_slots]
    exact baranyai_hall_condition hG Hak hlt s
  obtain ⟨f, hfinj, hfm⟩ :=
    (Finset.all_card_le_biUnion_card_iff_exists_injective _).mp hHallCond
  have hcomb : ∀ i, ∃ j, A i j = (f i).1 ∧ (A i j).card < k ∧
      (f i).2 < (n - U.card - 1).choose (k - (A i j).card - 1) := by
    intro i
    have hi := hfm i
    simp only [Finset.mem_biUnion, Finset.mem_filter, Finset.mem_image, Finset.mem_product,
      Finset.mem_singleton, Finset.mem_range] at hi
    obtain ⟨S, ⟨⟨j, _, rfl⟩, hj⟩, heq, hslot⟩ := hi
    exact ⟨j, heq.symm, hj, hslot⟩
  choose J hfst hltJ hslot using hcomb
  -- Within each fiber the second coordinate of the matching is injective.
  have hle : ∀ S ∈ U.powerset.filter (fun S => S.card < k),
      (Finset.univ.filter (fun i => A i (J i) = S)).card ≤
        (n - U.card - 1).choose (k - S.card - 1) := by
    intro S _
    rw [← Finset.card_range ((n - U.card - 1).choose (k - S.card - 1))]
    apply Finset.card_le_card_of_injOn (fun i => (f i).2)
    · intro i hi
      rw [Finset.mem_coe, Finset.mem_range, ← (Finset.mem_filter.mp hi).2]
      exact hslot i
    · intro i hi i' hi' heq
      simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and, hfst] at hi hi'
      exact hfinj (Prod.ext (hi.trans hi'.symm) heq)
  -- These bounds are all tight since the total number of slots is L.
  have hcol : Set.MapsTo (fun i => A i (J i)) ↑(Finset.univ : Finset (Fin L))
      ↑(U.powerset.filter (fun S => S.card < k)) := fun i _ =>
    Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (hG.1 i _), hltJ i⟩
  refine ⟨J, hltJ, fun S hSU hSk => (Finset.sum_eq_sum_iff_of_le hle).mp ?_ S
    (Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr hSU, hSk⟩)⟩
  rw [← Finset.card_eq_sum_card_fiberwise hcol, Finset.card_fin, baranyai_total hG Hak hlt]

private theorem baranyai_extend_struct {n k L a : ℕ} {U : Finset (Fin n)}
    {A : Fin L → Fin a → Finset (Fin n)} {x : Fin n} {J : Fin L → Fin a}
    (hG : baranyai_Good n k L a U A) (hx : x ∉ U)
    (J1 : ∀ i, (A i (J i)).card < k) :
    (∀ i j, baranyai_extend A J x i j ⊆ insert x U) ∧
    (∀ i j j', j ≠ j' → Disjoint (baranyai_extend A J x i j)
      (baranyai_extend A J x i j')) ∧
    (∀ i, Finset.univ.biUnion (baranyai_extend A J x i) = insert x U) ∧
    (∀ i j, (baranyai_extend A J x i j).card ≤ k) := by
  obtain ⟨hG1, hG2, hG3, hG4, _⟩ := hG
  have hxA : ∀ i j, x ∉ A i j := fun i j h => hx (hG1 i j h)
  have hsub : ∀ i j, baranyai_extend A J x i j ⊆ insert x U := by
    intro i j
    unfold baranyai_extend
    split
    · exact Finset.insert_subset_insert x (hG1 i j)
    · exact (hG1 i j).trans (Finset.subset_insert _ _)
  refine ⟨hsub, ?_, ?_, ?_⟩
  · intro i j j' hne
    unfold baranyai_extend
    split_ifs with hj hj'
    · exact (hne (hj.trans hj'.symm)).elim
    · exact Finset.disjoint_insert_left.mpr ⟨hxA i j', hG2 i j j' hne⟩
    · exact Finset.disjoint_insert_right.mpr ⟨hxA i j, hG2 i j j' hne⟩
    · exact hG2 i j j' hne
  · intro i
    refine Finset.Subset.antisymm (Finset.biUnion_subset.mpr fun j _ => hsub i j)
      (Finset.insert_subset_iff.mpr ⟨?_, ?_⟩)
    · exact Finset.mem_biUnion.mpr ⟨J i, Finset.mem_univ _, by simp [baranyai_extend]⟩
    · rw [← hG3 i]
      apply Finset.biUnion_mono
      intro j _
      unfold baranyai_extend
      split
      · exact Finset.subset_insert _ _
      · exact Finset.Subset.refl _
  · intro i j
    unfold baranyai_extend
    split
    · subst j
      exact (Finset.card_insert_le _ _).trans (J1 i)
    · exact hG4 i j

/-- For `J : Fin L → Fin a` and a decidable predicate `P` on positions, the positions
`(i, j)` with `P i j` and `j = J i` are as many as the rows `i` with `P i (J i)`. -/
private theorem baranyai_card_graph_filter {L a : ℕ} (J : Fin L → Fin a)
    (P : Fin L → Fin a → Prop) [∀ i j, Decidable (P i j)] :
    (Finset.univ.filter (fun p : Fin L × Fin a => P p.1 p.2 ∧ p.2 = J p.1)).card =
      (Finset.univ.filter (fun i : Fin L => P i (J i))).card := by
  apply Finset.card_nbij' Prod.fst (fun i => (i, J i))
  · rintro ⟨i, j⟩ hp
    obtain ⟨hP, rfl⟩ : P i j ∧ j = J i := by simpa using hp
    simpa using hP
  · intro i hi
    simpa using hi
  · rintro ⟨i, j⟩ hp
    obtain ⟨_, rfl⟩ : P i j ∧ j = J i := by simpa using hp
    rfl
  · intro i _
    rfl

private theorem baranyai_extend_cnt_mem {n k L a : ℕ} {U : Finset (Fin n)}
    {A : Fin L → Fin a → Finset (Fin n)} {x : Fin n} {J : Fin L → Fin a}
    (hG : baranyai_Good n k L a U A) (hx : x ∉ U)
    (J2 : ∀ S ⊆ U, S.card < k →
      (Finset.univ.filter (fun i : Fin L => A i (J i) = S)).card =
        (n - U.card - 1).choose (k - S.card - 1))
    (T : Finset (Fin n)) (hTU : T ⊆ insert x U) (hxT : x ∈ T) (hkT : T.card ≤ k) :
    baranyai_cnt (baranyai_extend A J x) T =
      (n - (insert x U).card).choose (k - T.card) := by
  have hset : Finset.univ.filter
      (fun p : Fin L × Fin a => baranyai_extend A J x p.1 p.2 = T) =
      Finset.univ.filter
        (fun p : Fin L × Fin a => A p.1 p.2 = T.erase x ∧ p.2 = J p.1) := by
    apply Finset.filter_congr
    rintro ⟨i, j⟩ _
    have hxA : x ∉ A i j := fun h => hx (hG.1 i j h)
    dsimp only [baranyai_extend]
    split_ifs with hj
    · rw [and_iff_left hj, ← Finset.insert_right_inj hxA (Finset.notMem_erase x T),
        Finset.insert_erase hxT]
    · have hne : A i j ≠ T := fun h => hxA (h.symm ▸ hxT)
      simp [hj, hne]
  have hSk := (Finset.card_erase_lt_of_mem hxT).trans_le hkT
  rw [baranyai_cnt, hset, baranyai_card_graph_filter J (fun i j => A i j = T.erase x),
    J2 _ (Finset.subset_insert_iff.mp hTU) hSk, Finset.card_insert_of_notMem hx,
    Nat.sub_sub, Nat.sub_sub, Finset.card_erase_add_one hxT]

private theorem baranyai_extend_cnt_not_mem {n k L a : ℕ} {U : Finset (Fin n)}
    {A : Fin L → Fin a → Finset (Fin n)} {x : Fin n} {J : Fin L → Fin a}
    (hG : baranyai_Good n k L a U A) (hlt : U.card < n) (hx : x ∉ U)
    (J1 : ∀ i, (A i (J i)).card < k)
    (J2 : ∀ S ⊆ U, S.card < k →
      (Finset.univ.filter (fun i : Fin L => A i (J i) = S)).card =
        (n - U.card - 1).choose (k - S.card - 1))
    (T : Finset (Fin n)) (hTU : T ⊆ insert x U) (hxT : x ∉ T) (hkT : T.card ≤ k) :
    baranyai_cnt (baranyai_extend A J x) T =
      (n - (insert x U).card).choose (k - T.card) := by
  have hTU' := (Finset.subset_insert_iff_of_notMem hxT).mp hTU
  obtain ⟨_, _, _, _, hcount⟩ := hG
  have hcnt := hcount T hTU' hkT
  unfold baranyai_cnt at hcnt ⊢
  -- Exactly the unchosen positions of the old fiber still have value T.
  have hset : Finset.univ.filter
      (fun p : Fin L × Fin a => A p.1 p.2 = T ∧ ¬ p.2 = J p.1) =
      Finset.univ.filter
        (fun p : Fin L × Fin a => baranyai_extend A J x p.1 p.2 = T) := by
    apply Finset.filter_congr
    rintro ⟨i, j⟩ _
    have hne : ∀ S : Finset (Fin n), insert x S ≠ T :=
      fun S h => hxT (h ▸ Finset.mem_insert_self x S)
    by_cases hj : j = J i <;> simp [baranyai_extend, hj, hne]
  have hsplit := Finset.card_filter_add_card_filter_not
    (s := Finset.univ.filter (fun p : Fin L × Fin a => A p.1 p.2 = T))
    (fun p => p.2 = J p.1)
  rw [Finset.filter_filter, baranyai_card_graph_filter J (fun i j => A i j = T),
    Finset.filter_filter, hset, hcnt] at hsplit
  by_cases hltT : T.card < k
  · rw [J2 T hTU' hltT, Nat.choose_eq_choose_pred_add (Nat.sub_pos_of_lt hlt)
      (Nat.sub_pos_of_lt hltT)] at hsplit
    rw [Finset.card_insert_of_notMem hx, ← Nat.sub_sub]
    exact Nat.add_left_cancel hsplit
  · have hzero : (Finset.univ.filter (fun i => A i (J i) = T)).card = 0 := by
      refine Finset.card_filter_eq_zero_iff.mpr fun i _ heq => ?_
      exact hltT (heq ▸ J1 i)
    simpa [hzero, le_antisymm hkT (not_lt.mp hltT)] using hsplit

private theorem baranyai_step {n k L a : ℕ} {U : Finset (Fin n)}
    {A : Fin L → Fin a → Finset (Fin n)}
    (hG : baranyai_Good n k L a U A) (Hak : a * k = n) {x : Fin n} (hx : x ∉ U) :
    ∃ A', baranyai_Good n k L a (insert x U) A' := by
  have hlt : U.card < n := by simpa using Finset.card_lt_univ_of_notMem hx
  obtain ⟨J, J1, J2⟩ := baranyai_choice hG Hak hlt
  obtain ⟨h1, h2, h3, h4⟩ := baranyai_extend_struct hG hx J1
  refine ⟨baranyai_extend A J x, h1, h2, h3, h4, ?_⟩
  intro T hTU hkT
  by_cases hxT : x ∈ T
  · exact baranyai_extend_cnt_mem hG hx J2 T hTU hxT hkT
  · exact baranyai_extend_cnt_not_mem hG hlt hx J1 J2 T hTU hxT hkT

private theorem baranyai_good_univ (n k L a : ℕ) (HLa : L * a = n.choose k)
    (Hak : a * k = n) :
    ∃ A : Fin L → Fin a → Finset (Fin n), baranyai_Good n k L a Finset.univ A := by
  refine Finset.induction_on (Finset.univ : Finset (Fin n)) ?_ ?_
  · exact ⟨_, baranyai_good_empty n k L a HLa⟩
  · intro a s hx ih
    obtain ⟨A, hA⟩ := ih
    obtain ⟨A', hA'⟩ := baranyai_step hA Hak hx
    exact ⟨A', hA'⟩

private theorem baranyai_extract (n k L a : ℕ)
    {A : Fin L → Fin a → Finset (Fin n)}
    (hG : baranyai_Good n k L a Finset.univ A) :
    ∃ P : Finset (Finset (Finset (Fin n))),
      P.biUnion id = Finset.powersetCard k Finset.univ ∧
        (∀ M₁ ∈ P, ∀ M₂ ∈ P, M₁ ≠ M₂ → Disjoint M₁ M₂) ∧
        ∀ M ∈ P, M.biUnion id = Finset.univ ∧
          ∀ e₁ ∈ M, ∀ e₂ ∈ M, e₁ ≠ e₂ → Disjoint e₁ e₂ := by
  obtain ⟨_, hdisj, hcover, hle, hcnt⟩ := hG
  -- With no vertices left, each block has size k and each k-set occurs exactly once.
  have hcard : ∀ i j, (A i j).card = k := by
    intro i j
    have hij := hle i j
    have hne : baranyai_cnt A (A i j) ≠ 0 := by
      rw [baranyai_cnt, ← Nat.pos_iff_ne_zero, Finset.card_pos]
      exact ⟨(i, j), by simp⟩
    rw [hcnt _ (Finset.subset_univ _) hij, Finset.card_fin, Nat.sub_self,
      Nat.choose_ne_zero_iff] at hne
    omega
  have honce : ∀ S : Finset (Fin n), S.card = k → ∃! p : Fin L × Fin a, A p.1 p.2 = S := by
    intro S hS
    rw [Fintype.existsUnique_iff_card_one]
    change baranyai_cnt A S = 1
    rw [hcnt S (Finset.subset_univ _) hS.le, hS, Nat.sub_self, Nat.choose_zero_right]
  refine ⟨Finset.univ.image (fun i => Finset.univ.image (A i)), ?_, ?_, ?_⟩
  · ext S
    simp only [Finset.image_biUnion, id, Finset.mem_biUnion, Finset.mem_image, Finset.mem_univ,
      true_and, Finset.mem_powersetCard_univ]
    constructor
    · rintro ⟨i, j, rfl⟩
      exact hcard i j
    · intro hS
      obtain ⟨⟨i, j⟩, hp⟩ := (honce S hS).exists
      exact ⟨i, j, hp⟩
  · simp only [Finset.forall_mem_image, Finset.mem_univ, forall_const]
    intro i i' hne
    refine Finset.disjoint_left.mpr fun S hS hS' => ?_
    obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hS
    obtain ⟨j', _, heq⟩ := Finset.mem_image.mp hS'
    have hp : (i, j) = (i', j') := (honce _ (hcard i j)).unique rfl heq
    exact hne (congrArg (fun r => Finset.univ.image (A r)) (congrArg Prod.fst hp))
  · simp only [Finset.forall_mem_image, Finset.mem_univ, forall_const, Finset.image_biUnion, id]
    intro i
    exact ⟨hcover i, fun j j' hne => hdisj i j j' (mt (congrArg (A i)) hne)⟩

/-- **Baranyai's theorem.** Let $n$ and $h$ be natural numbers with $h \mid n$, and let
$V = \{0, \dots, n-1\}$. The $h$-element subsets of $V$, the edges of the complete
$h$-uniform hypergraph on $V$, can be partitioned into perfect matchings: there is a finite
family $\mathcal{P}$ of sets of subsets of $V$ such that the union of the members of
$\mathcal{P}$ is exactly the set of $h$-element subsets of $V$, distinct members of
$\mathcal{P}$ are disjoint, and each member of $\mathcal{P}$ consists of pairwise disjoint sets
whose union is $V$.

Proves `Wanted` entry `baranyai_theorem`.

Source: statement `baranyai-s1` from https://en.wikipedia.org/wiki/Baranyai%27s_theorem.
-/
theorem baranyai_theorem : ∀ (n h : ℕ), h ∣ n →
    ∃ P : Finset (Finset (Finset (Fin n))),
      P.biUnion id = Finset.powersetCard h Finset.univ ∧
        (∀ M₁ ∈ P, ∀ M₂ ∈ P, M₁ ≠ M₂ → Disjoint M₁ M₂) ∧
        ∀ M ∈ P, M.biUnion id = Finset.univ ∧
          ∀ e₁ ∈ M, ∀ e₂ ∈ M, e₁ ≠ e₂ → Disjoint e₁ e₂ := by
  intro n h hd
  obtain ⟨L, a, Hak, HLa⟩ := baranyai_exists_dims n h hd
  obtain ⟨A, hA⟩ := baranyai_good_univ n h L a HLa Hak
  exact baranyai_extract n h L a hA

end
end MetaMathlibExt
