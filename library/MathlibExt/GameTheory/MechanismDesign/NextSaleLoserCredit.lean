/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Basic.Real.Basic
import Mathlib.Tactic

/-! # A credit for the first-sale loser in sequential second-price sales -/

@[expose] public noncomputable section
namespace MathlibExt.GameTheory.NextSaleLoserCredit

/-- **Combined cash receipts when a losing bidder gets a credit for the next sale.**
The first bids are $a,b$ with ties to the first buyer. In the second sale the raw
values are $x,y$. A voucher $d$ goes to the first-sale loser; it adds to that buyer's
second score and is subtracted from the payment only if that buyer wins. Each sale
uses the competing score as the gross price. In the region considered below the
second winner is strict and its net payment is nonnegative.

Source: Karlin and Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' 13 December 2016 edition, Definition 14.2.2, p. 237, specifies the
second-price rule. The inter-sale voucher is specified here. -/
def cash (a b x y d : ℝ) := if b≤a then b + (if y + d≤x then y + d else x - d)
  else a + (if y≤x + d then y - d else x + d)

/-- **The greatest aggregate receipts can come from a voucher that is never redeemed.**
First values are $u>v$ and second values $x,y$, additive across sales. Allow credit
$d$ from zero to $D$, with $u-v<2D$, $2D≤v$, $D≤y$ and $y+D<x$. Looking ahead to
the second sale gives first bids $u-2d$ and $v$. At the unique optimal credit
$(u-v)/2$ the first bidder wins both sales and the seller earns that credit amount
more than at zero. Raising the credit further changes the first winner, actually
redeems the credit, and cuts receipts below the no-credit level. The weak best-bid
comparison includes ties under either deterministic priority; no equilibrium
uniqueness for the sale of a single item is asserted.

Source: Karlin and Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' 13 December 2016 edition, Theorem 14.2.3, p. 237, compares bids to the
competitor's threshold. The continuation-adjusted values and receipts are derived here. -/
theorem credit (u v x y D : ℝ) (first : v < u) (switchable : u - v < 2 * D)
    (floor : 2 * D ≤ v) (cover : D ≤ y) (strong : y + D < x) :
    let K := (u - v) / 2; let A := fun d => u - 2 * d; let R := fun d => cash (A d) v x y d
    let payoff := fun (priority : Bool) (w z q b : ℝ) =>
      if q<b ∨ (q=b ∧ priority=true) then w - q else z
    (∀ priority w z q b, payoff priority w z q b≤payoff priority w z q (w - z)) ∧
      K ∈ Set.Ioo 0 D ∧ A K=v ∧ R K=v + y + K ∧
      (∀ d ∈ Set.Icc 0 D, 0≤A d ∧ 0≤y - d ∧ u + (x - (y + d)) - (x - (y - d))=A d ∧
        R d=(if d≤K then v + y + d else u + y - 3 * d) ∧ R d≤R K ∧
        (R d=R K ↔ d=K) ∧ (K<d → R d<R 0)) := by
  intro K A R payoff
  have lo : 0<K := by dsimp [K]; linarith
  have hi : K<D := by dsimp [K]; linarith
  have tie : A K=v := by dsimp [A, K]; ring
  have key d (hd : d ∈ Set.Icc 0 D) : R d=(if d≤K then v + y + d else u + y - 3 * d) := by
    have one : y + d≤x := by linarith [hd.2]
    have two : y≤x + d := by linarith [hd.1, hd.2]
    dsimp [R, cash, A, K]; split_ifs <;> linarith
  have top : R K=v + y + K := by simpa using key _ ⟨lo.le, hi.le⟩
  have base : R 0=v + y := by simpa [lo.le] using key 0 ⟨le_rfl, by linarith⟩
  refine ⟨?_,⟨lo, hi⟩, tie, top, ?_⟩
  · intro pr w z q b; dsimp [payoff]; split_ifs <;> grind
  · intro d hd; have less (h : K<d) : R d<R 0 := by
      have eq : R d=u + y - 3 * d := by simpa [not_le_of_gt h] using key d hd
      rw [base, eq]; dsimp [K] at h; linarith
    refine ⟨by dsimp [A]; linarith [hd.2], sub_nonneg.mpr (hd.2.trans cover),
      by dsimp [A]; ring, key _ hd, ?_, ?_, less⟩
    · by_cases small : d≤K
      · have eq : R d=v + y + d := by simpa [small] using key d hd
        rw [eq, top]; linarith only [small]
      · have e := less (lt_of_not_ge small); rw [top, base] at *; linarith only [e, lo]
    · constructor
      · intro e; by_contra diff; rcases lt_or_gt_of_ne diff with l|h
        · have eq : R d=v + y + d := by simpa [l.le] using key d hd
          rw [eq, top] at e; linarith
        · have fail := less h; rw [base, e, top] at fail; linarith
      · rintro rfl; rfl

end MathlibExt.GameTheory.NextSaleLoserCredit
