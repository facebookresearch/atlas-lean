/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic

/-! # Revenue changes under bidder insertion in a ranked slot auction -/

@[expose] public noncomputable section
namespace MathlibExt.GameTheory.RankedEntryRevenue

open Finset

/-- **Total expected payment from the slot externalities.** Index the $k$ slots starting at
zero. Let $d_j$ be click-rate drop from slot $j$ to its successor (zero clicks beyond the last
slot), and $b_j$ the $j$th bid in descending order, with zero padding if needed. Winner $i$
pays the externality from each rank $j≥i$, in expected money per search, not money per click.
Sum over the $k$ winners. The algebraic expression also allows unrestricted real inputs.

Source: Karlin and Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' 13 December 2016 edition, §15.5, equation (15.3), p. 275, gives the
per-search payment. This zero-indexed aggregation is defined here. -/
def revenue (k : ℕ) (d b : ℕ → ℝ) :=
  ∑ i ∈ range k,∑ j ∈ range k, if i ≤ j then d j * b (j + 1) else 0

/-- **Insertion into a ranked bid list.** Place a new bid $x$ at zero-based rank $t$, keeping
all earlier bids and shifting every incumbent at $t$ or later down one position. For the sorted
auction interpretation the new bid lies between adjacent bids, with either consistent order
at a tie. No order assumption is needed for the indexing operation itself.

Source: Karlin and Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' 13 December 2016 edition, equation (15.3), p. 275, describes rank externalities.
The ranked insertion map for comparing two auctions is defined here. -/
def insertBid (b : ℕ → ℝ) (t : ℕ) (x : ℝ) (j : ℕ) :=
  if j<t then b j else if j=t then x else b (j - 1)

/-- **Revenue gain on entry.** With nonincreasing incumbent bids and nonnegative click-rate
drops, inserting $x≥b_t$ at rank $t$ never lowers receipts. Layer $j$ is unaffected before
the entrant; its change at $j+1=t$ is $(j+1)d_j(x-b_{j+1})$, and for $j+1>t$ it is
$(j+1)d_j(b_j-b_{j+1})$. The revenue before entry equals the sum of $(j+1)d_jb_{j+1}$.
Zero-click slots and vanishing drops need no division.

Source: Karlin and Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' 13 December 2016 edition, §15.5.1, p. 275, decomposes sponsored search
into scaled unit auctions. This entry comparison and monotonicity are derived here. -/
theorem entry (k t : ℕ) (d b : ℕ → ℝ) (x : ℝ) (hd : ∀ j, 0 ≤ d j) (hb : Antitone b)
    (enter : b t ≤ x) : let W := fun j : ℕ => ((j : ℝ) + 1) * d j
    revenue k d b = ∑ j ∈ range k, W j * b (j + 1) ∧
    revenue k d (insertBid b t x) - revenue k d b = ∑ j ∈ range k, W j*
      (if j + 1<t then 0 else if j + 1=t then x - b (j + 1) else b j - b (j + 1)) ∧
    revenue k d b ≤ revenue k d (insertBid b t x) := by
  intro W
  have fold (p : ℕ → ℝ) : revenue k d p = ∑ j ∈ range k, W j * p (j + 1) := by
    unfold revenue; rw [sum_comm]; apply sum_congr rfl; intro j hj
    have sub : {i ∈ range k | i ≤ j} = range (j + 1) := by
      ext i; simp only [mem_filter, mem_range]; have := mem_range.mp hj; omega
    rw [← sum_filter, sub, sum_const, card_range, nsmul_eq_mul, Nat.cast_succ]; dsimp [W]; ring
  let changeAt := fun j => if j + 1<t then 0 else if j + 1=t then x - b (j + 1) else b j - b (j + 1)
  have eq : revenue k d (insertBid b t x) - revenue k d b = ∑ j ∈ range k, W j * changeAt j := by
    rw [fold, fold,← sum_sub_distrib]; apply sum_congr rfl; intro j _
    dsimp [insertBid, changeAt]; split_ifs <;> first | omega | ring
  refine ⟨fold b, eq, ?_⟩; apply sub_nonneg.mp; rw [eq]; apply sum_nonneg; intro j _
  have pos : 0 ≤ W j := mul_nonneg (by positivity) (hd j)
  apply mul_nonneg pos; dsimp [changeAt]; split_ifs with a e
  · exact le_rfl
  · rw [e]; linarith
  · exact sub_nonneg.mpr (hb (Nat.le_succ j))

/-- **Slope within a fixed entry rank.** Compare entrants $x$ and $y$ inserted at the same
rank $t$ in an auction with $k$ slots. The increase in receipts is $t d_{t-1}(y-x)$ for
$1≤t≤k$ and zero otherwise. Thus within the highest rank the entrant's bid does not affect
revenue, although it can change the winner. Inputs need not be distinct.

Source: Karlin and Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' 13 December 2016 edition, equation (15.3), p. 275, expresses charges at
fixed ranks. The entrant-specific slope, including both rank boundaries, is proved here. -/
theorem slope (k t : ℕ) (d b : ℕ → ℝ) (x y : ℝ) :
    revenue k d (insertBid b t y) - revenue k d (insertBid b t x) =
      if 0<t ∧ t ≤ k then (t : ℝ) * d (t - 1) * (y - x) else 0 := by
  unfold revenue; rw [← sum_sub_distrib]; simp_rw [← sum_sub_distrib]; rw [sum_comm]
  have each (i j : ℕ) :
      ((if i ≤ j then d j * insertBid b t y (j + 1) else 0)-
       (if i ≤ j then d j * insertBid b t x (j + 1) else 0)) =
      if j + 1=t then (if i ≤ j then d j * (y - x) else 0) else 0 := by
    unfold insertBid; split_ifs <;> first | omega | ring
  simp_rw [each]; cases t with
  | zero => simp
  | succ s =>
    simp only [Nat.succ.injEq, sum_ite_irrel, sum_const_zero]; rw [sum_ite_eq']
    by_cases h : s<k
    · have sub : {i ∈ range k | i ≤ s} = range (s + 1) := by ext i; simp; omega
      simp only [mem_range, lt_add_iff_pos_left, Order.lt_add_one_iff, zero_le,
        Order.add_one_le_iff, true_and, Nat.cast_add, Nat.cast_one, add_tsub_cancel_right]
      rw [← sum_filter, sub]; simp; ring
    · simp [h, show ¬ s + 1 ≤ k by omega]

end MathlibExt.GameTheory.RankedEntryRevenue
