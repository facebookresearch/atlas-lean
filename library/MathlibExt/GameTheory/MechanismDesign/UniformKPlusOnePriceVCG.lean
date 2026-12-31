/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.GameTheory.MechanismDesign.UniformKPlusOnePrice
import Mathlib.Data.Finset.Card
import Mathlib.Tactic

@[expose] public section

/-!
# Welfare and VCG payments of the uniform (k+1)-st price auction

The truthfulness, individual rationality and order-statistic description of the critical bids are
proved in `MathlibExt.GameTheory.MechanismDesign.UniformPrice`. This file proves the two remaining
claims:

* `wins_maximize_welfare`: with nonnegative bids, the winners achieve the maximum total reported
  bid among all subsets of at most `k` bidders.
* `price_eq_vcgPayment`: with nonnegative bids and `k > 0`, every bidder's uniform `(k+1)`-st
  price payment `price` (its critical bid if it wins, `0` if it loses) equals its VCG
  (Clarke pivot) payment.

## References

* [Vickrey, *Counterspeculation, auctions, and competitive sealed tenders* (§IV, p. 24;
  §V, p. 26)][vickrey1961counterspeculation] (not read; unverified)
* [Nisan, *Introduction to mechanism design (for computer scientists)* (Section 9.3,
  p. 216)][nisan2007mechanism] (not read; unverified)
-/

open Finset MathlibExt.GameTheory.MechanismDesign.UniformPrice

namespace WantedExt.GameTheory.UniformKPlusOnePriceWanted

private def rankKey {α : Type*} [LinearOrder α] {n : ℕ} (b : Fin n → α) (j : Fin n) :
    α ×ₗ (Fin n)ᵒᵈ :=
  toLex (b j, OrderDual.toDual j)

private theorem outranks_iff_rankKey_lt {α : Type*} [LinearOrder α] {n : ℕ}
    (b : Fin n → α) (j i : Fin n) :
    Outranks b j i ↔ rankKey b i < rankKey b j := by
  simp only [Outranks, rankKey, Prod.Lex.lt_iff]
  constructor
  · rintro (h | ⟨h, hlt⟩)
    · exact Or.inl h
    · exact Or.inr ⟨h.symm, hlt⟩
  · rintro (h | ⟨h, hlt⟩)
    · exact Or.inl h
    · exact Or.inr ⟨h.symm, hlt⟩

private theorem outranks_trans {α : Type*} [LinearOrder α] {n : ℕ} {b : Fin n → α}
    {a c d : Fin n} (h1 : Outranks b a c) (h2 : Outranks b c d) : Outranks b a d := by
  rw [outranks_iff_rankKey_lt] at h1 h2 ⊢
  exact lt_trans h2 h1

private theorem outranks_irrefl {α : Type*} [LinearOrder α] {n : ℕ}
    (b : Fin n → α) (i : Fin n) :
    ¬ Outranks b i i := by
  rw [outranks_iff_rankKey_lt]
  exact lt_irrefl _

private theorem rankKey_injective {α : Type*} [LinearOrder α] {n : ℕ} (b : Fin n → α) :
    Function.Injective (rankKey b) := by
  intro i j h
  have := congrArg (fun x => OrderDual.ofDual (ofLex x).2) h
  simpa [rankKey] using this

private def winsOn {α : Type*} [LinearOrder α] {n : ℕ} (U : Finset (Fin n)) (k : ℕ)
    (b : Fin n → α) : Finset (Fin n) :=
  U.filter fun i => (U.filter fun j => Outranks b j i).card < k

private theorem winsOn_univ {α : Type*} [LinearOrder α] {n : ℕ} (k : ℕ) (b : Fin n → α) :
    winsOn univ k b = univ.filter (fun j => Wins k b j) := rfl

private theorem card_winsOn_le {α : Type*} [LinearOrder α] {n : ℕ} (U : Finset (Fin n))
    (k : ℕ) (b : Fin n → α) : (winsOn U k b).card ≤ k := by
  by_contra h
  push Not at h
  set W := winsOn U k b
  have hne : W.Nonempty := card_pos.mp (by omega)
  obtain ⟨i, hi, hmin⟩ := exists_min_image W (rankKey b) hne
  have hsub : W.erase i ⊆ U.filter fun j => Outranks b j i := by
    intro j hj
    obtain ⟨hji, hjW⟩ := mem_erase.mp hj
    have hlt : rankKey b i < rankKey b j :=
      lt_of_le_of_ne (hmin j hjW) fun heq => hji (rankKey_injective b heq).symm
    exact mem_filter.mpr ⟨(mem_filter.mp hjW).1, (outranks_iff_rankKey_lt b j i).mpr hlt⟩
  have hwi : (U.filter fun j => Outranks b j i).card < k := (mem_filter.mp hi).2
  have := card_le_card hsub
  rw [card_erase_of_mem hi] at this
  omega

private theorem le_card_winsOn_of_not_subset {α : Type*} [LinearOrder α] {n : ℕ}
    (U : Finset (Fin n)) (k : ℕ) (b : Fin n → α) (hne : (U \ winsOn U k b).Nonempty) :
    k ≤ (winsOn U k b).card := by
  set W := winsOn U k b
  obtain ⟨i, hi, hmax⟩ := exists_max_image (U \ W) (rankKey b) hne
  have hiU : i ∈ U := (mem_sdiff.mp hi).1
  have hiW : i ∉ W := (mem_sdiff.mp hi).2
  have hsub : U.filter (fun j => Outranks b j i) ⊆ W := by
    intro j hj
    have hjU : j ∈ U := (mem_filter.mp hj).1
    have hout : Outranks b j i := (mem_filter.mp hj).2
    by_contra hjW
    have hle := hmax j (mem_sdiff.mpr ⟨hjU, hjW⟩)
    exact not_lt_of_ge hle ((outranks_iff_rankKey_lt b j i).mp hout)
  have hge : k ≤ (U.filter fun j => Outranks b j i).card := by
    by_contra hlt
    exact hiW (mem_filter.mpr ⟨hiU, Nat.lt_of_not_ge hlt⟩)
  exact hge.trans (card_le_card hsub)

private theorem card_winsOn_eq {α : Type*} [LinearOrder α] {n : ℕ}
    (U : Finset (Fin n)) (k : ℕ) (b : Fin n → α) (hU : k ≤ U.card) :
    (winsOn U k b).card = k := by
  have hle : (winsOn U k b).card ≤ k := card_winsOn_le U k b
  by_contra hne_eq
  have hlt : (winsOn U k b).card < k := lt_of_le_of_ne hle hne_eq
  have hsdiff : (U \ winsOn U k b).Nonempty := by
    by_contra hemp
    rw [not_nonempty_iff_eq_empty, sdiff_eq_empty_iff_subset] at hemp
    have : U.card ≤ (winsOn U k b).card := card_le_card hemp
    omega
  have := le_card_winsOn_of_not_subset U k b hsdiff
  omega

private theorem le_of_mem_winsOn_of_not_mem {α : Type*} [LinearOrder α] {n : ℕ}
    {U : Finset (Fin n)} {k : ℕ} {b : Fin n → α} {x y : Fin n}
    (hxU : x ∈ U) (hxW : x ∉ winsOn U k b) (hyW : y ∈ winsOn U k b) : b x ≤ b y := by
  have hxy : x ≠ y := fun h => hxW (h ▸ hyW)
  have hyU : y ∈ U := (mem_filter.mp hyW).1
  have hout : Outranks b y x := by
    rcases lt_or_gt_of_ne (fun h => hxy (rankKey_injective b h)) with h | h
    · exact (outranks_iff_rankKey_lt b y x).mpr h
    · exfalso
      have hsub : U.filter (fun l => Outranks b l x) ⊆ U.filter (fun l => Outranks b l y) := by
        intro l hl
        refine mem_filter.mpr ⟨(mem_filter.mp hl).1, ?_⟩
        exact outranks_trans (mem_filter.mp hl).2 ((outranks_iff_rankKey_lt b x y).mpr h)
      have hxge : k ≤ (U.filter fun l => Outranks b l x).card := by
        by_contra hlt
        exact hxW (mem_filter.mpr ⟨hxU, Nat.lt_of_not_ge hlt⟩)
      have hylt : (U.filter fun l => Outranks b l y).card < k := (mem_filter.mp hyW).2
      have := card_le_card hsub
      omega
  rcases hout with h | ⟨h, -⟩
  · exact h.le
  · exact h.ge

private theorem sum_le_sum_winsOn {n : ℕ} (U : Finset (Fin n)) (k : ℕ) (b : Fin n → ℝ)
    (hb : ∀ j, 0 ≤ b j) {S : Finset (Fin n)} (hSU : S ⊆ U) (hS : S.card ≤ k) :
    ∑ j ∈ S, b j ≤ ∑ j ∈ winsOn U k b, b j := by
  set W := winsOn U k b
  have hS_split : ∑ j ∈ S, b j = ∑ j ∈ S \ W, b j + ∑ j ∈ S ∩ W, b j := by
    rw [← sum_union (disjoint_sdiff_inter S W), sdiff_union_inter]
  have hW_split : ∑ j ∈ W, b j = ∑ j ∈ W \ S, b j + ∑ j ∈ S ∩ W, b j := by
    rw [inter_comm, ← sum_union (disjoint_sdiff_inter W S), sdiff_union_inter]
  rw [hS_split, hW_split]
  refine add_le_add_left ?_ _
  by_cases hemp : (S \ W).Nonempty
  · obtain ⟨x₀, hx₀, hmax⟩ := exists_max_image (S \ W) b hemp
    have hx₀U : x₀ ∈ U := hSU (mem_sdiff.mp hx₀).1
    have hx₀W : x₀ ∉ W := (mem_sdiff.mp hx₀).2
    have hWge : k ≤ W.card :=
      le_card_winsOn_of_not_subset U k b ⟨x₀, mem_sdiff.mpr ⟨hx₀U, hx₀W⟩⟩
    have hSc : (S \ W).card + (S ∩ W).card = S.card := by
      rw [← card_union_of_disjoint (disjoint_sdiff_inter S W), sdiff_union_inter]
    have hWc : (W \ S).card + (S ∩ W).card = W.card := by
      rw [inter_comm, ← card_union_of_disjoint (disjoint_sdiff_inter W S), sdiff_union_inter]
    have hcard : (S \ W).card ≤ (W \ S).card := by omega
    calc ∑ x ∈ S \ W, b x
        ≤ ∑ _ ∈ S \ W, b x₀ := sum_le_sum fun x hx => hmax x hx
      _ = (S \ W).card • b x₀ := sum_const _
      _ ≤ (W \ S).card • b x₀ := nsmul_le_nsmul_left (hb x₀) hcard
      _ = ∑ _ ∈ W \ S, b x₀ := (sum_const _).symm
      _ ≤ ∑ y ∈ W \ S, b y := sum_le_sum fun y hy =>
          le_of_mem_winsOn_of_not_mem hx₀U hx₀W (mem_sdiff.mp hy).1
  · rw [not_nonempty_iff_eq_empty.mp hemp, sum_empty]
    exact sum_nonneg fun y _ => hb y

private theorem sup'_eq_sum_winsOn {n : ℕ} (U : Finset (Fin n)) (k : ℕ) (b : Fin n → ℝ)
    (hb : ∀ j, 0 ≤ b j) :
    (U.powerset.filter fun S => S.card ≤ k).sup'
        ⟨∅, mem_filter.mpr ⟨empty_mem_powerset _, by simp⟩⟩ (fun S => ∑ j ∈ S, b j) =
      ∑ j ∈ winsOn U k b, b j := by
  refine le_antisymm ?_ ?_
  · refine sup'_le _ _ fun S hS => ?_
    obtain ⟨hSp, hSc⟩ := mem_filter.mp hS
    exact sum_le_sum_winsOn U k b hb (mem_powerset.mp hSp) hSc
  · exact le_sup' (fun S => ∑ j ∈ S, b j)
      (mem_filter.mpr ⟨mem_powerset.mpr (filter_subset _ _), card_winsOn_le U k b⟩)

/-- **The `k` highest bids maximize reported welfare.** With nonnegative bids, no set of at most
`k` bidders has a larger total bid than the winners.

Source: [Vickrey, *Counterspeculation, auctions, and competitive sealed tenders* (§IV, p. 24;
§V, p. 26)][vickrey1961counterspeculation] (not read; unverified); the units go to the highest
bids, and the proof is derived here. -/
theorem wins_maximize_welfare {n : ℕ} (k : ℕ) (b : Fin n → ℝ) (hb : ∀ j, 0 ≤ b j)
    (S : Finset (Fin n)) (hS : S.card ≤ k) :
    ∑ j ∈ S, b j ≤ ∑ j ∈ univ.filter (fun j => Wins k b j), b j :=
  sum_le_sum_winsOn univ k b hb (subset_univ S) hS

/-- **The uniform `(k+1)`-st price payments are the VCG payments.** With nonnegative bids and
`k > 0`, every bidder's payment `price` (its critical bid if it wins, `0` if it loses) equals
its VCG (Clarke pivot) payment.

Source: [Nisan, *Introduction to mechanism design (for computer scientists)* (Section 9.3,
p. 216)][nisan2007mechanism] (not read; unverified) (background on VCG payments); the
coincidence with `price` and its proof are derived here. -/
theorem price_eq_vcgPayment {n : ℕ} {k : ℕ} (hk : 0 < k) (b : Fin n → ℝ)
    (hb : ∀ j, 0 ≤ b j) (i : Fin n) :
    price k b i = vcgPayment k b i := by
  unfold vcgPayment
  rw [sup'_eq_sum_winsOn (univ.erase i) k b hb]
  set W := winsOn univ k b
  set W' := winsOn (univ.erase i) k b
  have hW_eq : (univ.filter fun j => Wins k b j) = W := rfl
  rw [hW_eq]
  have hsub_erase : W.erase i ⊆ W' := by
    intro j hj
    obtain ⟨hji, hjW⟩ := mem_erase.mp hj
    refine mem_filter.mpr ⟨mem_erase.mpr ⟨hji, mem_univ _⟩, ?_⟩
    exact lt_of_le_of_lt (card_le_card fun l hl =>
      mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hl).2⟩) (mem_filter.mp hjW).2
  by_cases hw : Wins k b i
  · have hiW : i ∈ W := mem_filter.mpr ⟨mem_univ _, hw⟩
    unfold price
    simp only [hw, ↓reduceIte]
    by_cases hemp : thresholds k b i = ∅
    · have hc0 : critical k b i = 0 := by unfold critical; simp [hemp]
      rw [hc0]
      have hcard_lt : (univ.erase i).card < k := by
        by_contra hge
        have := (thresholds_nonempty_iff hk b i).mpr (Nat.le_of_not_lt hge)
        rw [hemp] at this
        exact not_nonempty_empty this
      have hW'_eq : W' = univ.erase i := by
        ext j
        simp only [W', winsOn, mem_filter, and_iff_left_iff_imp]
        intro hj
        exact lt_of_le_of_lt (card_le_card (filter_subset _ _)) hcard_lt
      have hW_univ : W = univ := by
        ext j
        simp only [W, winsOn, mem_filter, mem_univ, true_and, iff_true]
        have hsub : univ.filter (fun l => Outranks b l j) ⊆ univ.erase j := fun l hl =>
          mem_erase.mpr ⟨fun h => outranks_irrefl b j (h ▸ (mem_filter.mp hl).2), mem_univ _⟩
        have hcard_j : (univ.erase j).card = (univ.erase i).card := by
          simp [card_erase_of_mem]
        exact lt_of_le_of_lt (card_le_card hsub) (hcard_j.trans_lt hcard_lt)
      rw [hW'_eq, hW_univ, sub_self]
    · have hne : (thresholds k b i).Nonempty := nonempty_iff_ne_empty.mpr hemp
      have hcard_ge : k ≤ (univ.erase i).card := (thresholds_nonempty_iff hk b i).mp hne
      have hW'_card : W'.card = k := card_winsOn_eq (univ.erase i) k b hcard_ge
      have hW_card : W.card = k :=
        card_winsOn_eq univ k b (hcard_ge.trans (card_le_card (erase_subset _ _)))
      have hWe_card : (W.erase i).card = k - 1 := by rw [card_erase_of_mem hiW, hW_card]
      have hsdiff_card : (W' \ W.erase i).card = 1 := by
        rw [card_sdiff_of_subset hsub_erase, hW'_card, hWe_card]
        omega
      obtain ⟨j₀, hj₀_eq⟩ := card_eq_one.mp hsdiff_card
      have hj₀_mem : j₀ ∈ W' \ W.erase i := hj₀_eq ▸ mem_singleton_self j₀
      have hj₀W' : j₀ ∈ W' := (mem_sdiff.mp hj₀_mem).1
      have hj₀_not_We : j₀ ∉ W.erase i := (mem_sdiff.mp hj₀_mem).2
      have hj₀_ne : j₀ ≠ i := (mem_erase.mp (mem_filter.mp hj₀W').1).1
      have hj₀_not_W : j₀ ∉ W := fun h => hj₀_not_We (mem_erase.mpr ⟨hj₀_ne, h⟩)
      have hW'_ins : W' = insert j₀ (W.erase i) := by
        rw [← singleton_union, ← hj₀_eq, sdiff_union_of_subset hsub_erase]
      have hsum_diff : ∑ j ∈ W', b j - ∑ j ∈ W.erase i, b j = b j₀ := by
        rw [hW'_ins, sum_insert hj₀_not_We, add_sub_cancel_right]
      rw [hsum_diff]
      have hr_lt : ((univ.erase i).filter fun l => Outranks b l j₀).card < k :=
        (mem_filter.mp hj₀W').2
      have hr_ge : k ≤ (univ.filter fun l => Outranks b l j₀).card := by
        by_contra hlt
        exact hj₀_not_W (mem_filter.mpr ⟨mem_univ _, Nat.lt_of_not_ge hlt⟩)
      have hr_step : (univ.filter fun l => Outranks b l j₀).card ≤
          ((univ.erase i).filter fun l => Outranks b l j₀).card + 1 := by
        have hsub : univ.filter (fun l => Outranks b l j₀) ⊆
            insert i ((univ.erase i).filter fun l => Outranks b l j₀) := by
          intro l hl
          by_cases hli : l = i
          · exact mem_insert.mpr (Or.inl hli)
          · exact mem_insert.mpr (Or.inr (mem_filter.mpr ⟨mem_erase.mpr ⟨hli, mem_univ _⟩,
              (mem_filter.mp hl).2⟩))
        exact (card_le_card hsub).trans (card_insert_le _ _)
      refine le_antisymm ?_ ?_
      · by_contra hlt
        have hsub : ((univ.erase i).filter fun l => critical k b i ≤ b l) ⊆
            (univ.erase i).filter fun l => Outranks b l j₀ := by
          intro l hl
          exact mem_filter.mpr ⟨(mem_filter.mp hl).1,
            Or.inl (lt_of_lt_of_le (lt_of_not_ge hlt) (mem_filter.mp hl).2)⟩
        have := (le_card_critical_le hne).trans (card_le_card hsub)
        omega
      · have hmem_thr : b j₀ ∈ thresholds k b i := by
          unfold thresholds
          refine mem_filter.mpr ⟨mem_image.mpr ⟨j₀, (mem_filter.mp hj₀W').1, rfl⟩, ?_⟩
          have hsub : insert j₀ ((univ.erase i).filter fun l => Outranks b l j₀) ⊆
              (univ.erase i).filter fun l => b j₀ ≤ b l := by
            intro l hl
            rcases mem_insert.mp hl with rfl | hl
            · exact mem_filter.mpr ⟨(mem_filter.mp hj₀W').1, le_rfl⟩
            · refine mem_filter.mpr ⟨(mem_filter.mp hl).1, ?_⟩
              rcases (mem_filter.mp hl).2 with h | ⟨h, -⟩
              · exact h.le
              · exact h.ge
          have hj₀_not_in : j₀ ∉ (univ.erase i).filter fun l => Outranks b l j₀ := fun h =>
            outranks_irrefl b j₀ (mem_filter.mp h).2
          have hcard_ins : (insert j₀ ((univ.erase i).filter fun l => Outranks b l j₀)).card =
              ((univ.erase i).filter fun l => Outranks b l j₀).card + 1 :=
            card_insert_of_notMem hj₀_not_in
          have := card_le_card hsub
          omega
        rw [critical_eq hne]
        exact le_max' _ _ hmem_thr
  · unfold price
    simp only [hw, ↓reduceIte]
    have hiW : i ∉ W := fun h => hw (mem_filter.mp h).2
    have hW'_eq : W' = W.erase i := by
      refine subset_antisymm ?_ hsub_erase
      intro j hj
      have hj_ne : j ≠ i := (mem_erase.mp (mem_filter.mp hj).1).1
      have hj_lt : ((univ.erase i).filter fun l => Outranks b l j).card < k :=
        (mem_filter.mp hj).2
      refine mem_erase.mpr ⟨hj_ne, mem_filter.mpr ⟨mem_univ _, ?_⟩⟩
      by_cases hij : Outranks b i j
      · exfalso
        have hi_ge : k ≤ (univ.filter fun l => Outranks b l i).card := Nat.le_of_not_lt hw
        have hsub : univ.filter (fun l => Outranks b l i) ⊆
            (univ.erase i).filter fun l => Outranks b l j := by
          intro l hl
          have hli : l ≠ i := fun h => outranks_irrefl b i (h ▸ (mem_filter.mp hl).2)
          exact mem_filter.mpr ⟨mem_erase.mpr ⟨hli, mem_univ _⟩,
            outranks_trans (mem_filter.mp hl).2 hij⟩
        have := hi_ge.trans (card_le_card hsub)
        omega
      · have heq : univ.filter (fun l => Outranks b l j) =
            (univ.erase i).filter fun l => Outranks b l j := by
          ext l
          simp only [mem_filter, mem_univ, true_and, mem_erase, and_true]
          constructor
          · intro hl
            exact ⟨fun h => hij (h ▸ hl), hl⟩
          · exact And.right
        change (univ.filter fun l => Outranks b l j).card < k
        rw [heq]
        exact hj_lt
    rw [hW'_eq, sub_self]

end WantedExt.GameTheory.UniformKPlusOnePriceWanted
