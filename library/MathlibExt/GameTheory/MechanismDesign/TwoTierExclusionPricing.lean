/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Basic.Real.Basic
public import MathlibExt.GameTheory.MechanismDesign.RandomSamplingOptimalPrice
import Mathlib.Tactic

/-! # Leave-one-out pricing on two bid levels -/

@[expose] public noncomputable section
namespace MathlibExt.GameTheory.TwoTierExclusionPricing

/-- **Posted price on two bid levels.** Suppose $h$ bidders offer $H$, the remaining
bidders offer $L$, and there are $n$ bidders in total. Return $H$ if $nL\le hH$ and $L$
otherwise, so the high price is chosen at equality. For $0<L<H$, `samplePrice_bids` shows
that these are the offers of leave-one-out optimal pricing on the two-level bid vector.

Source: Karlin and Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' 13 December 2016 edition, Example 15.6.4, p. 281, compares two candidate
prices on its bid vector. This tie convention and general two-level comparison are defined here. -/
def price (H L : ℝ) (h n : ℕ) := if (n : ℝ) * L ≤ (h : ℝ) * H then H else L

/-- **Closed-form receipts with an excluded own bid.** Let $0<L<H$. In a group with $h+2$ high bids
and $l+1$ low bids, each high bidder is offered `price H L (h+1) (h+l+2)` and each low bidder
`price H L (h+2) (h+l+2)` (these are the leave-one-out offers by `samplePrice_bids`). A bidder
accepts and pays the offer when it is at most its bid, and pays nothing otherwise.
`auctionRevenue_eq_receipts` identifies this with `auctionRevenue h l H L`.

Source: Karlin and Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' 13 December 2016 edition, Example 15.6.4, p. 281, computes receipts for a
particular group of high and low bidders. The finite-count revenue convention is defined here. -/
def receipts (h l : ℕ) (H L : ℝ) :=
  let nh := h + 2; let nl := l + 1; let N := nh + nl - 1
  let ph := price H L (nh - 1) N; let pl := price H L nh N
  (nh : ℝ) * ph + (nl : ℝ) * (if pl ≤ L then pl else 0)

/-- **The two-level bid vector.** There are $h+2$ high bids $H$, indexed by the left
summand, and $l+1$ low bids $L$, indexed by the right summand. -/
def bids (h l : ℕ) (H L : ℝ) : Fin (h + 2) ⊕ Fin (l + 1) → ℝ
  | .inl _ => H
  | .inr _ => L

open MechanismDesign.RandomSampling in
/-- **Revenue of leave-one-out optimal pricing on the two-level bid vector.** Each bidder is
offered `samplePrice` of the other bids: the largest bid among those maximizing posted-price
revenue on the bid vector with its own bid removed. A bidder pays the offered price when it
is at most its bid. -/
def auctionRevenue (h l : ℕ) (H L : ℝ) : ℝ :=
  ∑ i, (samplePrice (Finset.univ.erase i) (bids h l H L)).elim 0
    (fun p => if p ≤ bids h l H L i then p else 0)

open MechanismDesign.RandomSampling in
private theorem samplePrice_two_level {ι : Type*} (T : Finset ι) (b : ι → ℝ) {H L : ℝ}
    (hL : 0 < L) (hH : L < H) (hb : ∀ j ∈ T, b j = H ∨ b j = L) (hi : ∃ j ∈ T, b j = H) :
    samplePrice T b = some (price H L (T.filter (fun j => b j = H)).card T.card) := by
  classical
  set c := (T.filter (fun j => b j = H)).card
  have revH : sampleRevenue T b H = H * c := by
    unfold sampleRevenue; congr 3; apply Finset.filter_congr; intro j hj
    rcases hb j hj with e | e <;> rw [e]
    · exact ⟨fun _ => rfl, fun _ => le_rfl⟩
    · exact ⟨fun z => absurd z (not_le.mpr hH), fun z => by rw [z]⟩
  have revL : sampleRevenue T b L = L * T.card := by
    unfold sampleRevenue; congr 3; apply Finset.filter_true_of_mem; intro j hj
    rcases hb j hj with e | e <;> rw [e]
    linarith
  have inImg (q : ℝ) (hq : q ∈ T.image b) : q = H ∨ q = L := by
    obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hq; exact hb j hj
  obtain ⟨j0, hj0, e0⟩ := hi
  have Himg : H ∈ T.image b := Finset.mem_image.mpr ⟨j0, hj0, e0⟩
  obtain ⟨p, hp⟩ := samplePrice_isSome b ⟨j0, hj0⟩
  have g := samplePrice_isGreatest hp
  have pm := mem_optimalPrices.mp g.1
  rw [hp]; congr 1; unfold price
  have cle : c ≤ T.card := Finset.card_filter_le _ _
  split_ifs with hc
  · have Hopt : H ∈ optimalPrices T b := by
      refine mem_optimalPrices.mpr ⟨Himg, fun q hq => ?_⟩
      rcases inImg q hq with rfl | rfl
      · exact le_rfl
      · rw [revH, revL]; linarith
    have := g.2 Hopt
    rcases inImg p pm.1 with h | h <;> [exact h; (rw [h] at this; linarith)]
  · replace hc := lt_of_not_ge hc
    rcases inImg p pm.1 with h | h
    · exfalso
      have Lmem : L ∈ T.image b := by
        by_contra no
        have all : c = T.card := by
          apply le_antisymm cle; apply Finset.card_le_card; intro j hj
          refine Finset.mem_filter.mpr ⟨hj, ?_⟩
          rcases hb j hj with e | e
          · exact e
          · exact absurd (Finset.mem_image.mpr ⟨j, hj, e⟩) no
        rw [all] at hc; nlinarith [(Nat.cast_nonneg T.card : (0:ℝ) ≤ T.card)]
      have := pm.2 L Lmem; rw [h, revH, revL] at this; linarith
    · exact h

private theorem card_erase_filter {ι : Type*} [Fintype ι] [DecidableEq ι] (P : ι → Prop)
    [DecidablePred P] (i : ι) :
    ((Finset.univ.erase i).filter P).card + (if P i then 1 else 0) =
      (Finset.univ.filter P).card := by
  rw [Finset.filter_erase]; split_ifs with h
  · exact Finset.card_erase_add_one (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)
  · rw [Finset.erase_eq_of_notMem (fun m => h (Finset.mem_filter.mp m).2)]; rfl

/-- **Each leave-one-out offer is a two-level optimal price.** For $0<L<H$, on the bid vector
with $h+2$ high bids $H$ and $l+1$ low bids $L$, the bidder `i` is offered `samplePrice` of the
other bids equal to `price H L (h+1) (h+l+2)` if its own bid is $H$ and
`price H L (h+2) (h+l+2)` otherwise. -/
theorem samplePrice_bids (h l : ℕ) (H L : ℝ) (hL : 0 < L) (hH : L < H)
    (i : Fin (h + 2) ⊕ Fin (l + 1)) :
    MechanismDesign.RandomSampling.samplePrice (Finset.univ.erase i) (bids h l H L) =
      some (price H L (h + 2 - (if bids h l H L i = H then 1 else 0)) (h + l + 2)) := by
  classical
  have ne : H ≠ L := ne_of_gt hH
  have tot : (Finset.univ.filter (fun j => bids h l H L j = H)).card = h + 2 := by
    rw [Finset.card_filter, Fintype.sum_sum_type]; simp [bids, ne.symm]
  rw [samplePrice_two_level _ _ hL hH]
  · congr 2
    · have := card_erase_filter (fun j => bids h l H L j = H) i; omega
    · rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ,
        Fintype.card_sum, Fintype.card_fin, Fintype.card_fin]; omega
  · intro j _; cases j <;> simp [bids]
  · rcases i with a | a
    · refine ⟨.inl (if a = 0 then 1 else 0), ?_, rfl⟩
      simp only [Finset.mem_erase, ne_eq, Finset.mem_univ, and_true, Sum.inl.injEq]
      split_ifs with z
      · rw [z]; exact one_ne_zero
      · exact Ne.symm z
    · exact ⟨.inl 0, by simp, rfl⟩

/-- **The leave-one-out revenue equals the closed-form receipts.** For $0<L<H$, the
revenue of leave-one-out optimal pricing on the bid vector with $h+2$ high and $l+1$ low
bids equals `receipts h l H L`. -/
theorem auctionRevenue_eq_receipts (h l : ℕ) (H L : ℝ) (hL : 0 < L) (hH : L < H) :
    auctionRevenue h l H L = receipts h l H L := by
  classical
  have ne : H ≠ L := ne_of_gt hH
  have offer := samplePrice_bids h l H L hL hH
  unfold auctionRevenue receipts
  rw [Fintype.sum_sum_type]; simp only [offer, bids, Option.elim, ite_true, ne.symm, ite_false]
  have n : h + 2 + (l + 1) - 1 = h + l + 2 := by omega
  have pH (x : ℕ) : price H L x (h + l + 2) ≤ H := by unfold price; split_ifs <;> linarith
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, n,
    show h + 2 - 1 = h + 1 by omega, show h + 2 - 0 = h + 2 by omega, pH, ite_true]

/-- **Three revenue regimes with the boundary ties included.** Consider the revenue
`auctionRevenue h l H L` of leave-one-out optimal pricing on the bid vector with $u=h+2$ high
bids $H$ and $v=l+1$ low bids $L$. Both leave-one-out profiles have $u+v-1$
bidders. If $(u+v-1)L≤(u-1)H$, every offer is high and revenue is $uH$. If instead
$uH<(u+v-1)L$, every offer is low and revenue is $(u+v)L$. Between these two regions only
high bidders buy, all at $L$, giving $uL$. Here $0<L<H$; ties select the high price.

Source: Karlin and Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' 13 December 2016 edition, Example 15.6.4, p. 281, gives one interior bad
profile and states arbitrarily poor revenue is possible. The full partition is proved here. -/
theorem regimes (h l : ℕ) (H L : ℝ) (hL : 0 < L) (hH : L < H) :
    let u : ℝ := (h : ℝ) + 2; let v : ℝ := (l : ℝ) + 1; let k := (u + v - 1) * L
    auctionRevenue h l H L = if k ≤ (u - 1) * H then u * H else
      if u * H < k then (u + v) * L else u * L := by
  intro u v k
  rw [auctionRevenue_eq_receipts h l H L hL hH]
  have n : h + 2 + (l + 1) - 1 = h + l + 2 := by omega
  simp only [receipts, price, n, Nat.cast_add, Nat.cast_one, Nat.cast_ofNat]
  dsimp [u, v, k]; split_ifs <;> push_cast at * <;> nlinarith

/-- **Unbounded benchmark ratio with only two high bidders.** For $m≥2$ take two bids equal
to $m$ and $m$ bids equal to one (`bids 0 (m - 1) m 1`). The benchmark
`DigitalGoods.F2` of this bid vector, the best revenue of a posted price selling at least two
units, is $2m$, whereas leave-one-out optimal pricing earns two. Thus the benchmark divided by
the auction revenue is exactly $m$, with no growth in the number of high bids needed.

Source: Karlin and Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' 13 December 2016 edition, Example 15.6.4, p. 281, states unbounded weakness
relative to the two-sale benchmark. The two-high-bid family and exact ratio are proved here. -/
theorem two_high (m : ℕ) (hm : 2 ≤ m) :
    let r := auctionRevenue 0 (m - 1) m 1
    let benchmark := MechanismDesign.DigitalGoods.F2 (bids 0 (m - 1) m 1)
    r=2 ∧ benchmark=2 * m ∧ benchmark / r=m := by
  intro r benchmark
  have h := regimes 0 (m - 1) (m : ℝ) 1 (by norm_num) (by exact_mod_cast (by omega : 1 < m))
  have cast : ((m - 1 : ℕ) : ℝ) = (m : ℝ) - 1 := by rw [Nat.cast_sub (by omega)]; norm_num
  change r = _ at h; rw [cast] at h
  have m2 : (2 : ℝ) ≤ m := by exact_mod_cast hm
  have eq : r=2 := by norm_num at h; split_ifs at h <;> nlinarith
  open MechanismDesign.DigitalGoods in
  have win (p : ℝ) : (winners (bids 0 (m - 1) m 1) p : ℝ) =
      (if p ≤ m then 2 else 0) + (if p ≤ 1 then (m : ℝ) else 0) := by
    have e : ((m - 1 + 1 : ℕ) : ℝ) = m := by rw [Nat.sub_add_cancel (by omega : 1 ≤ m)]
    rw [winners_eq_sum, Fintype.sum_sum_type]
    by_cases h1 : p ≤ m <;> by_cases h2 : p ≤ 1 <;> simp [bids, h1, h2, e]
  have be : benchmark=2 * m := by
    apply MechanismDesign.DigitalGoods.benchmark_eq_of (by positivity)
    · rintro (i | i) hi
      · simp only [MechanismDesign.DigitalGoods.priceRevenue, bids, win, le_refl, ite_true]
        have : ¬ (m : ℝ) ≤ 1 := by linarith
        simp [this]; linarith
      · simp only [MechanismDesign.DigitalGoods.priceRevenue, bids, win]
        simp [show (1 : ℝ) ≤ m by linarith]; linarith
    · refine Or.inr ⟨.inl 0, ?_, ?_⟩
      · have w := win (m : ℝ); have : ¬ (m : ℝ) ≤ 1 := by linarith
        simp only [le_refl, ite_true, this, ite_false, add_zero] at w
        simp only [bids]; exact_mod_cast w.ge
      · simp only [MechanismDesign.DigitalGoods.priceRevenue, bids, win]
        have : ¬ (m : ℝ) ≤ 1 := by linarith
        simp [this]; ring
  exact ⟨eq, be, by rw [be, eq]; ring⟩

end MathlibExt.GameTheory.TwoTierExclusionPricing
