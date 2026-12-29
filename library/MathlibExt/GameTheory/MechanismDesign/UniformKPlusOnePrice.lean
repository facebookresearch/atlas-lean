/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.Order.Group.Defs
public import Mathlib.Data.Fintype.Card
public import Mathlib.Data.Finset.Max
public import Mathlib.Data.Fin.VecNotation
public import Mathlib.Algebra.Order.Group.Int
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Finset.Powerset
import Mathlib.Algebra.Order.Group.Basic
import Mathlib.Data.Finset.Card
import Mathlib.Tactic

@[expose] public section

/-!
# The uniform (k+1)-st price auction for k identical units

Unit-demand bidders `Fin n` bid in a linearly ordered additive group (the reals in the page). The
`k` highest bids win, ties broken toward the lower index (`Wins`). Each winner pays its critical
bid (`critical`): the `k`-th highest bid of the other bidders, or `0` when there are fewer than `k`
other bidders.

* `wins_of_critical_lt`, `not_wins_of_lt_critical`, `wins_of_thresholds_empty`: when there are at
  least `k` other bidders the critical bid is the order-statistic cutoff (above it a bidder wins,
  below it it loses, and at equality the index decides); with fewer than `k` other bidders every
  bid wins and the price `0` is a payment convention, not the boundary of a winning set. The
  critical bid does not depend on the bidder's own bid (`critical_update`). On a discrete bid group
  it need not be the least winning bid (with one unit, integer bids and a lower-index opponent at
  `5`, the other bidder pays `5` whenever it wins but its least winning bid is `6`); on the
  source's nonnegative real bids it is the infimum of the winning bids.
* `critical_is_kPlusOneSt`: for a winner with at least `k` competitors it is the `(k+1)`-st
  highest bid overall; `critical_one`: for `k = 1` it is the highest competing bid if there is one
  (otherwise `0`), as in Vickrey's second-price auction.
* `card_winners_le`: at most `k` units are awarded.
* `truthful`, `utility_nonneg`, `price_of_not_wins`: the auction is DSIC, individually rational
  for nonnegative values, and normalized.
* `discriminatory_not_truthful`: charging each winner the next-lower bid is not DSIC.

That, for nonnegative bids, the winners maximize reported welfare and, when `k > 0`, every
bidder's payment `price` (its critical bid if it wins, `0` if it loses) coincides with its VCG
payment `vcgPayment` are proved in
`MathlibExt.GameTheory.MechanismDesign.UniformKPlusOnePriceVCG`.

## References

* W. Vickrey, "Counterspeculation, auctions, and competitive sealed tenders", J. Finance 16
  (1961), 8–37: §III, pp. 20–21 (the single-lot second-price auction), §IV, p. 24 (simultaneous
  identical units) and §V, p. 26 (the sealed-bid first-rejected-bid rule, full-value bidding and
  unit demand).
* Background: N. Nisan, "Introduction to mechanism design (for computer scientists)", in
  N. Nisan, T. Roughgarden, É. Tardos and V. V. Vazirani (eds.), Algorithmic Game Theory,
  Cambridge University Press (2007), pp. 209–242, Sections 9.3 "Mechanisms with Money" (p. 216)
  and 9.4 "Implementation in Dominant Strategies" (p. 222).
-/

open Finset

namespace MathlibExt.GameTheory.MechanismDesign.UniformPrice

section Order

variable {α : Type*} [LinearOrder α] {n : ℕ}

/-- Bidder `j` outranks bidder `i` under bids `b`: a higher bid, ties broken toward the lower
index.

Source: W. Vickrey, "Counterspeculation, auctions, and competitive sealed tenders", J. Finance 16
(1961), 8–37, §V, p. 26 (sealed bids for identical units, the highest bids accepted). The
index tie-break is the page's convention. -/
def Outranks (b : Fin n → α) (j i : Fin n) : Prop := b i < b j ∨ (b j = b i ∧ j < i)

instance (b : Fin n → α) : DecidableRel (Outranks b) := fun j i => by
  unfold Outranks; infer_instance

/-- Bidder `i` wins one of the `k` units: fewer than `k` bidders outrank it.

Source: W. Vickrey, "Counterspeculation, auctions, and competitive sealed tenders", J. Finance 16
(1961), 8–37, §V, p. 26 (the highest bids are accepted, one unit each). -/
def Wins (k : ℕ) (b : Fin n → α) (i : Fin n) : Prop :=
  (univ.filter fun j => Outranks b j i).card < k

instance (k : ℕ) (b : Fin n → α) (i : Fin n) : Decidable (Wins k b i) := by
  unfold Wins; infer_instance

/-- The bid values `y` of other bidders such that at least `k` other bidders bid at least `y`.

Derived here. -/
def thresholds (k : ℕ) (b : Fin n → α) (i : Fin n) : Finset α :=
  ((univ.erase i).image b).filter fun y => k ≤ ((univ.erase i).filter fun j => y ≤ b j).card

/-- The thresholds of bidder `i` do not depend on its own bid.

Derived here. -/
theorem thresholds_update (k : ℕ) (b : Fin n → α) (i : Fin n) (x : α) :
    thresholds k (Function.update b i x) i = thresholds k b i := by
  have h : ∀ j ∈ univ.erase i, Function.update b i x j = b j := fun j hj =>
    Function.update_of_ne (ne_of_mem_erase hj) _ _
  unfold thresholds
  rw [image_congr h]
  exact filter_congr fun y _ => by rw [filter_congr fun j hj => by rw [h j hj]]

/-- Given a set `P` of at least `k > 0` other bidders, the least of their bids is a threshold, is
the bid of one of them, and lies below each of their bids.

Derived here. -/
theorem exists_threshold {k : ℕ} (hk : 0 < k) (b : Fin n → α) (i : Fin n) {P : Finset (Fin n)}
    (hP : P ⊆ univ.erase i) (hcard : k ≤ P.card) :
    ∃ j₀ ∈ P, b j₀ ∈ thresholds k b i ∧ ∀ j ∈ P, b j₀ ≤ b j := by
  have hne : P.Nonempty := card_pos.mp (lt_of_lt_of_le hk hcard)
  obtain ⟨j₀, hj₀, hmin⟩ := exists_min_image P b hne
  refine ⟨j₀, hj₀, ?_, hmin⟩
  unfold thresholds
  rw [mem_filter, mem_image]
  refine ⟨⟨j₀, hP hj₀, rfl⟩, hcard.trans (card_le_card fun j hj => ?_)⟩
  rw [mem_filter]
  exact ⟨hP hj, hmin j hj⟩

/-- Bidders who outrank `i` are other bidders bidding at least `b i`.

Derived here. -/
theorem outranks_subset (b : Fin n → α) (i : Fin n) :
    (univ.filter fun j => Outranks b j i) ⊆ (univ.erase i).filter fun j => b i ≤ b j := by
  intro j hj
  rw [mem_filter] at hj ⊢
  rcases hj.2 with h | ⟨h, hlt⟩
  · exact ⟨mem_erase.mpr ⟨fun e => by subst e; exact lt_irrefl _ h, mem_univ _⟩, h.le⟩
  · exact ⟨mem_erase.mpr ⟨hlt.ne, mem_univ _⟩, h.ge⟩

/-- A losing bidder has a threshold at or above its own bid.

Derived here. -/
theorem exists_threshold_of_not_wins {k : ℕ} (hk : 0 < k) {b : Fin n → α} {i : Fin n}
    (hw : ¬ Wins k b i) : ∃ y ∈ thresholds k b i, b i ≤ y := by
  unfold Wins at hw
  push Not at hw
  obtain ⟨j₀, hj₀, hy, -⟩ := exists_threshold hk b i (filter_subset _ _)
    (hw.trans (card_le_card (outranks_subset b i)))
  exact ⟨b j₀, hy, (mem_filter.mp hj₀).2⟩

/-- **With fewer than `k` competitors, a bidder always wins.** If there is no threshold, bidder `i`
wins whatever it bids.

Derived here. -/
theorem wins_of_thresholds_empty {k : ℕ} (hk : 0 < k) {b : Fin n → α} {i : Fin n}
    (h : thresholds k b i = ∅) : Wins k b i := by
  by_contra hw
  obtain ⟨y, hy, -⟩ := exists_threshold_of_not_wins hk hw
  rw [h] at hy
  exact absurd hy (notMem_empty _)

end Order

section Critical

variable {α : Type*} [LinearOrder α] [Zero α] {n : ℕ}

/-- The critical bid of bidder `i`: the `k`-th highest bid of the other bidders, or `0` when there
are fewer than `k` other bidders (then every bid of `i` wins, and `0` is a payment convention).

Source: W. Vickrey, "Counterspeculation, auctions, and competitive sealed tenders", J. Finance 16
(1961), 8–37, §V, p. 26 (each accepted bidder pays the first rejected bid). The price `0`
with spare units is the page's convention. -/
def critical (k : ℕ) (b : Fin n → α) (i : Fin n) : α :=
  if h : (thresholds k b i).Nonempty then (thresholds k b i).max' h else 0

/-- The payment of bidder `i`: the critical bid if it wins, `0` otherwise.

Source: W. Vickrey, "Counterspeculation, auctions, and competitive sealed tenders", J. Finance 16
(1961), 8–37, §V, p. 26 (the uniform first-rejected-bid price). -/
def price (k : ℕ) (b : Fin n → α) (i : Fin n) : α := if Wins k b i then critical k b i else 0

/-- The critical bid of bidder `i` does not depend on its own bid.

Derived here. -/
theorem critical_update (k : ℕ) (b : Fin n → α) (i : Fin n) (x : α) :
    critical k (Function.update b i x) i = critical k b i := by
  unfold critical
  simp only [thresholds_update]

/-- With a threshold, the critical bid is the largest threshold.

Derived here. -/
theorem critical_eq {k : ℕ} {b : Fin n → α} {i : Fin n} (h : (thresholds k b i).Nonempty) :
    critical k b i = (thresholds k b i).max' h := by
  unfold critical; simp [h]

/-- **Above the critical bid, a bidder wins.**

Derived here. -/
theorem wins_of_critical_lt {k : ℕ} (hk : 0 < k) {b : Fin n → α} {i : Fin n}
    (h : critical k b i < b i) : Wins k b i := by
  by_contra hw
  obtain ⟨y, hy, hle⟩ := exists_threshold_of_not_wins hk hw
  have hyc : y ≤ critical k b i := by
    rw [critical_eq ⟨y, hy⟩]; exact le_max' _ _ hy
  exact absurd (lt_of_lt_of_le h (hle.trans hyc)) (lt_irrefl _)

/-- **Below the critical bid, a bidder loses** (when there are at least `k` competitors).

Derived here. -/
theorem not_wins_of_lt_critical {k : ℕ} {b : Fin n → α} {i : Fin n}
    (hne : (thresholds k b i).Nonempty) (h : b i < critical k b i) : ¬ Wins k b i := by
  intro hw
  have hc := max'_mem _ hne
  rw [← critical_eq hne] at hc
  unfold thresholds at hc
  rw [mem_filter] at hc
  have hsub : ((univ.erase i).filter fun j => critical k b i ≤ b j) ⊆
      univ.filter fun j => Outranks b j i := by
    intro j hj
    rw [mem_filter] at hj ⊢
    exact ⟨mem_univ _, Or.inl (lt_of_lt_of_le h hj.2)⟩
  exact absurd (hc.2.trans (card_le_card hsub)) (not_le.mpr hw)

/-- The critical bid is the bid of another bidder.

Derived here. -/
theorem exists_eq_critical {k : ℕ} {b : Fin n → α} {i : Fin n}
    (hne : (thresholds k b i).Nonempty) : ∃ j ≠ i, b j = critical k b i := by
  have hc := max'_mem _ hne
  rw [← critical_eq hne] at hc
  unfold thresholds at hc
  obtain ⟨j, hj, he⟩ := mem_image.mp (mem_filter.mp hc).1
  exact ⟨j, ne_of_mem_erase hj, he⟩

/-- At least `k` other bidders bid at least the critical bid.

Derived here. -/
theorem le_card_critical_le {k : ℕ} {b : Fin n → α} {i : Fin n}
    (hne : (thresholds k b i).Nonempty) :
    k ≤ ((univ.erase i).filter fun j => critical k b i ≤ b j).card := by
  have hc := max'_mem _ hne
  rw [← critical_eq hne] at hc
  unfold thresholds at hc
  exact (mem_filter.mp hc).2

/-- Fewer than `k` other bidders bid strictly more than the critical bid: it is the `k`-th highest
bid of the others.

Derived here. -/
theorem card_critical_lt_lt {k : ℕ} (hk : 0 < k) {b : Fin n → α} {i : Fin n}
    (hne : (thresholds k b i).Nonempty) :
    ((univ.erase i).filter fun j => critical k b i < b j).card < k := by
  by_contra h
  push Not at h
  obtain ⟨j₀, hj₀, hy, -⟩ := exists_threshold hk b i (filter_subset _ _) h
  have h1 : critical k b i < b j₀ := (mem_filter.mp hj₀).2
  have h2 : b j₀ ≤ critical k b i := by rw [critical_eq hne]; exact le_max' _ _ hy
  exact absurd (lt_of_lt_of_le h1 h2) (lt_irrefl _)

omit [Zero α] in
/-- Thresholds exist exactly when there are at least `k > 0` other bidders.

Derived here. -/
theorem thresholds_nonempty_iff {k : ℕ} (hk : 0 < k) (b : Fin n → α) (i : Fin n) :
    (thresholds k b i).Nonempty ↔ k ≤ (univ.erase i).card := by
  constructor
  · rintro ⟨y, hy⟩
    unfold thresholds at hy
    exact (mem_filter.mp hy).2.trans (card_le_card (filter_subset _ _))
  · intro h
    obtain ⟨j₀, -, hy, -⟩ := exists_threshold hk b i subset_rfl h
    exact ⟨_, hy⟩

/-- **The critical bid of a winner is the `(k+1)`-st highest bid.** If bidder `i` wins and there are
at least `k` other bidders, then at least `k + 1` bidders bid at least the critical bid and at most
`k` bid strictly more.

Derived here.

Source: W. Vickrey, "Counterspeculation, auctions, and competitive sealed tenders", J. Finance 16
(1961), 8–37, §V, p. 26 (the first rejected bid, the `(k+1)`-st highest bid). -/
theorem critical_is_kPlusOneSt {k : ℕ} (hk : 0 < k) {b : Fin n → α} {i : Fin n}
    (hne : (thresholds k b i).Nonempty) (hw : Wins k b i) :
    k + 1 ≤ (univ.filter fun j => critical k b i ≤ b j).card ∧
      (univ.filter fun j => critical k b i < b j).card ≤ k := by
  have hi : critical k b i ≤ b i := not_lt.mp fun h => not_wins_of_lt_critical hne h hw
  constructor
  · have hsub : insert i ((univ.erase i).filter fun j => critical k b i ≤ b j) ⊆
        univ.filter fun j => critical k b i ≤ b j := by
      intro j hj
      rcases mem_insert.mp hj with rfl | hj
      · exact mem_filter.mpr ⟨mem_univ _, hi⟩
      · exact mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hj).2⟩
    have hnot : i ∉ (univ.erase i).filter fun j => critical k b i ≤ b j := fun h =>
      (mem_erase.mp (mem_filter.mp h).1).1 rfl
    calc k + 1 ≤ ((univ.erase i).filter fun j => critical k b i ≤ b j).card + 1 :=
          Nat.add_le_add_right (le_card_critical_le hne) 1
      _ = (insert i ((univ.erase i).filter fun j => critical k b i ≤ b j)).card :=
          (card_insert_of_notMem hnot).symm
      _ ≤ _ := card_le_card hsub
  · have hsub : (univ.filter fun j => critical k b i < b j) ⊆
        insert i ((univ.erase i).filter fun j => critical k b i < b j) := by
      intro j hj
      by_cases hji : j = i
      · exact mem_insert.mpr (Or.inl hji)
      · exact mem_insert.mpr (Or.inr (mem_filter.mpr ⟨mem_erase.mpr ⟨hji, mem_univ _⟩,
          (mem_filter.mp hj).2⟩))
    calc _ ≤ (insert i ((univ.erase i).filter fun j => critical k b i < b j)).card :=
          card_le_card hsub
      _ ≤ ((univ.erase i).filter fun j => critical k b i < b j).card + 1 := card_insert_le _ _
      _ ≤ k := card_critical_lt_lt hk hne

/-- **Vickrey's case `k = 1`.** With at least one other bidder, the critical bid is the highest bid
of the other bidders.

Derived here.

Source: W. Vickrey, "Counterspeculation, auctions, and competitive sealed tenders", J. Finance 16
(1961), 8–37, §III, pp. 20–21 (the single-lot second-price auction). -/
theorem critical_one {b : Fin n → α} {i : Fin n} (hne : (thresholds 1 b i).Nonempty) :
    (∀ j ≠ i, b j ≤ critical 1 b i) ∧ ∃ j ≠ i, b j = critical 1 b i := by
  refine ⟨fun j hj => not_lt.mp fun h => ?_, exists_eq_critical hne⟩
  have h0 := card_critical_lt_lt one_pos hne
  have : j ∈ (univ.erase i).filter fun j => critical 1 b i < b j :=
    mem_filter.mpr ⟨mem_erase.mpr ⟨hj, mem_univ _⟩, h⟩
  have := card_pos.mpr ⟨j, this⟩
  omega

end Critical

section Winners

variable {α : Type*} [LinearOrder α] {n : ℕ}

/-- **At most `k` units are awarded.**

Derived here: the lowest-ranked of more than `k` winners would be outranked by at least `k` of
them. -/
theorem card_winners_le (k : ℕ) (b : Fin n → α) : (univ.filter fun i => Wins k b i).card ≤ k := by
  by_contra h
  push Not at h
  set W := univ.filter fun i => Wins k b i
  have hne : W.Nonempty := card_pos.mp (by omega)
  obtain ⟨i, hi, hmin⟩ := exists_min_image W (fun j => toLex (b j, OrderDual.toDual j)) hne
  have hsub : W.erase i ⊆ univ.filter fun j => Outranks b j i := by
    intro j hj
    obtain ⟨hji, hjW⟩ := mem_erase.mp hj
    have hle := hmin j hjW
    refine mem_filter.mpr ⟨mem_univ _, ?_⟩
    rcases (Prod.Lex.le_iff.mp hle) with h1 | ⟨h1, h2⟩
    · exact Or.inl h1
    · exact Or.inr ⟨h1.symm, lt_of_le_of_ne (OrderDual.toDual_le_toDual.mp h2) hji⟩
  have hwi : Wins k b i := (mem_filter.mp hi).2
  unfold Wins at hwi
  have := card_le_card hsub
  rw [card_erase_of_mem hi] at this
  omega

end Winners

section Utility

variable {α : Type*} [AddCommGroup α] [LinearOrder α] [IsOrderedAddMonoid α] {n : ℕ}

/-- The quasilinear utility `v − price` of a winning bidder `i` with value `v`, and `0` for a
loser.

Source: W. Vickrey, "Counterspeculation, auctions, and competitive sealed tenders", J. Finance 16
(1961), 8–37, §III, pp. 20–21 (a bidder's gain is its value less its payment). -/
def utility (k : ℕ) (v : α) (b : Fin n → α) (i : Fin n) : α :=
  if Wins k b i then v - price k b i else 0

omit [IsOrderedAddMonoid α] in
/-- **Losers pay nothing** (normalization).

Derived here. -/
theorem price_of_not_wins {k : ℕ} {b : Fin n → α} {i : Fin n} (h : ¬ Wins k b i) :
    price k b i = 0 := by
  unfold price; simp [h]

omit [IsOrderedAddMonoid α] in
/-- The utility of bidder `i` after changing its own bid, in terms of its fixed critical bid.

Derived here. -/
theorem utility_update (k : ℕ) (v : α) (b : Fin n → α) (i : Fin n) (x : α) :
    utility k v (Function.update b i x) i =
      if Wins k (Function.update b i x) i then v - critical k b i else 0 := by
  unfold utility price
  split_ifs <;> simp [critical_update]

/-- **The uniform `(k+1)`-st price auction is DSIC.** For `k > 0`, whatever the other bids, bidding
the true value `v` gives bidder `i` at least the utility of any other bid `x`.

Derived here.

Source: W. Vickrey, "Counterspeculation, auctions, and competitive sealed tenders", J. Finance 16
(1961), 8–37, §III, pp. 20–21 and §V, p. 26 (under the first-rejected-bid rule, bidding
full value is optimal). -/
theorem truthful {k : ℕ} (hk : 0 < k) (b : Fin n → α) (i : Fin n) (v x : α) :
    utility k v (Function.update b i x) i ≤ utility k v (Function.update b i v) i := by
  rw [utility_update, utility_update]
  have hT : ∀ y, thresholds k (Function.update b i y) i = thresholds k b i :=
    thresholds_update k b i
  have hC : ∀ y, critical k (Function.update b i y) i = critical k b i := critical_update k b i
  by_cases hemp : thresholds k b i = ∅
  · have h1 := wins_of_thresholds_empty hk (b := Function.update b i x) (i := i)
      (by rw [hT]; exact hemp)
    have h2 := wins_of_thresholds_empty hk (b := Function.update b i v) (i := i)
      (by rw [hT]; exact hemp)
    simp [h1, h2]
  · have hne : (thresholds k b i).Nonempty := nonempty_iff_ne_empty.mpr hemp
    rcases lt_trichotomy v (critical k b i) with h | h | h
    · have hl : ¬ Wins k (Function.update b i v) i :=
        not_wins_of_lt_critical (by rw [hT]; exact hne) (by
          rw [Function.update_self, hC]; exact h)
      simp only [hl, ↓reduceIte]
      split_ifs
      · exact (sub_neg.mpr h).le
      · exact le_rfl
    · subst h
      split_ifs <;> simp
    · have hw : Wins k (Function.update b i v) i :=
        wins_of_critical_lt hk (by rw [Function.update_self, hC]; exact h)
      simp only [hw, ↓reduceIte]
      split_ifs
      · exact le_rfl
      · exact (sub_pos.mpr h).le

/-- **Individual rationality.** A truthful bidder with a nonnegative value gets nonnegative utility.

Derived here.

Source: W. Vickrey, "Counterspeculation, auctions, and competitive sealed tenders", J. Finance 16
(1961), 8–37, §V, p. 26. -/
theorem utility_nonneg (k : ℕ) (b : Fin n → α) (i : Fin n) {v : α} (hv : 0 ≤ v) :
    0 ≤ utility k v (Function.update b i v) i := by
  rw [utility_update]
  split_ifs with hw
  · by_cases hemp : thresholds k b i = ∅
    · have : critical k b i = 0 := by
        unfold critical; simp [hemp]
      rw [this, sub_zero]; exact hv
    · have hne : (thresholds k b i).Nonempty := nonempty_iff_ne_empty.mpr hemp
      have : critical k b i ≤ v := not_lt.mp fun h =>
        not_wins_of_lt_critical (by rw [thresholds_update]; exact hne)
          (by rw [Function.update_self, critical_update]; exact h) hw
      exact sub_nonneg.mpr this
  · exact le_rfl

/-- A discriminatory price: a winner pays the highest bid among the bidders it outranks (`0` if
there is none).

Source: W. Vickrey, "Counterspeculation, auctions, and competitive sealed tenders", J. Finance 16
(1961), 8–37, §V, p. 26, contrasts the uniform price with pay-your-own-bid pricing; this
next-lower rule is defined here. -/
def discPrice (b : Fin n → α) (i : Fin n) : α :=
  if h : (univ.filter fun j => Outranks b i j).Nonempty then
    ((univ.filter fun j => Outranks b i j).image b).max' (h.image b)
  else 0

/-- Utility under the discriminatory price.

Source: W. Vickrey, "Counterspeculation, auctions, and competitive sealed tenders", J. Finance 16
(1961), 8–37, §V, p. 26 (background); defined here. -/
def discUtility (k : ℕ) (v : α) (b : Fin n → α) (i : Fin n) : α :=
  if Wins k b i then v - discPrice b i else 0

end Utility

/-- **Discriminatory next-lower prices are not DSIC.** With two units and values `10, 8, 1`, the
bidder with value `10` gains by bidding `7`: truthfully it pays `8` (utility `2`); bidding `7` it
still wins and pays `1` (utility `9`).

Derived here.

Source: W. Vickrey, "Counterspeculation, auctions, and competitive sealed tenders", J. Finance 16
(1961), 8–37, §V, p. 26 (background: discriminatory pricing distorts
bids). -/
theorem discriminatory_not_truthful :
    discUtility 2 (10 : ℤ) ![10, 8, 1] 0 <
      discUtility 2 10 (Function.update ![10, 8, 1] 0 7) 0 := by
  decide

/-- The VCG payment of bidder `i`: the best total bid of at most `k` other bidders, minus the
total bid of the other winners.

Source: N. Nisan, "Introduction to mechanism design (for computer scientists)", in Algorithmic Game
Theory, Cambridge University Press (2007), pp. 209–242, Section 9.3 "Mechanisms with Money",
p. 216 (background on VCG payments); the formula is written out here. -/
noncomputable def vcgPayment {n : ℕ} (k : ℕ) (b : Fin n → ℝ) (i : Fin n) : ℝ :=
  ((univ.erase i).powerset.filter fun S => S.card ≤ k).sup' ⟨∅, mem_filter.mpr
      ⟨empty_mem_powerset _, by simp⟩⟩ (fun S => ∑ j ∈ S, b j) -
    ∑ j ∈ (univ.filter fun j => Wins k b j).erase i, b j

end MathlibExt.GameTheory.MechanismDesign.UniformPrice
