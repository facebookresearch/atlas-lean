/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Algorithms.Lean.DynamicProgramming.Knapsack
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Data.Fintype.Basic

import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Knapsack auctions solved exactly by dynamic programming

A knapsack auction has `n` bidders. Bidder `i` has a public weight `w i ∈ ℕ` and a private value
for being selected; it reports a bid `b i ∈ ℕ`. A set `S` of bidders is feasible for the public
capacity `W` when `∑ i ∈ S, w i ≤ W`. This module runs the verified bottom-up dynamic program
`Cslib.Algorithms.Lean.TimeM.Knapsack.solve` on the items `(w i, b i)` and reads its chosen
indices as the set of winners (`winners`).

* `winners_feasible`, `winners_optimal`: the winners are feasible and maximize the reported
  welfare `∑ i ∈ S, b i` over all feasible sets (`welfare_eq_value`: this is the reported DP
  value).
* `winners_laterExcludedFirst`, `eq_winners_iff`, `mem_winners_iff`: ties among optimal sets
  follow a fixed priority on indices. The dynamic program excludes the later-indexed item when
  including and excluding it give equal value; so the winners are the unique optimal feasible
  set that, compared with any other optimal one, excludes first at the largest index where they
  differ (`Knapsack.LaterExcludedFirst`).
* `mem_winners_mono`: the allocation is monotone in each bidder's own bid. This holds for every
  exact welfare maximizer, whatever its tie rule.
* `critical`: the smallest bid at which bidder `i` wins against the others' bids, found by
  `Nat.find` over the actual solver; it does not depend on `i`'s own bid (`critical_update`).
  A bidder that fits wins exactly when its bid is at least `critical` (`mem_winners_update_iff`).
  A bidder that does not fit never wins (`not_mem_winners_of_lt`); its unused cutoff is zero.
  The least winning integer can differ from the infimum for a real-valued report: in the
  three-item example the later bidder loses at eight and must bid nine, not eight, to win.
* `truthful`: charging winners their critical bid and losers nothing makes truthful bidding a
  dominant strategy for natural-number values; truthful utility is nonnegative
  (`utility_truthful_nonneg`). If a fitting bidder's true value equals its critical bid, bidding
  truthfully wins with zero utility.
* `solve_time_not_polynomial`: the exact cost `n (W + 1) + n` of `solve` is not bounded by any
  polynomial in the bit length `Nat.log2 W + 1` of the capacity (already for a one-item list).
  Doubling a positive capacity adds one bit and adds `n W` table cells.

## References

* T. Roughgarden, *CS364A: Algorithmic Game Theory*, Stanford, Fall 2013, Lecture 4,
  Sections 1.1–1.4 (knapsack auctions; welfare maximization by dynamic programming in
  pseudo-polynomial time), and Lecture 3, Theorem 4.3 (Myerson's lemma: monotone allocations with
  threshold payments are DSIC).
* S. Dasgupta, C. Papadimitriou and U. Vazirani, *Algorithms*, Section 6.4 (the recurrence).
-/

@[expose] public section

set_option autoImplicit false

namespace Cslib.Algorithms.Lean.TimeM.Knapsack.Auction

open Finset

variable {n : ℕ}

/-- **Knapsack market.** The item list `[(w 0, b 0), …, (w (n-1), b (n-1))]` of public weights
and reported bids. -/
def market (w b : Fin n → ℕ) : List Item := List.ofFn fun i => ⟨w i, b i⟩

theorem length_market (w b : Fin n → ℕ) : (market w b).length = n := by
  simp [market]

/-- The identification of item indices of `market w b` with bidders. -/
def toBidder (w b : Fin n → ℕ) : Fin (market w b).length ↪ Fin n :=
  ⟨Fin.cast (length_market w b), Fin.cast_injective _⟩

/-- The inverse identification of bidders with item indices of `market w b`. -/
def ofBidder (w b : Fin n → ℕ) : Fin n ↪ Fin (market w b).length :=
  ⟨Fin.cast (length_market w b).symm, Fin.cast_injective _⟩

theorem map_ofBidder_map_toBidder (w b : Fin n → ℕ) (T : Finset (Fin n)) :
    (T.map (ofBidder w b)).map (toBidder w b) = T := by
  ext j
  simp [ofBidder, toBidder]

theorem totalWeight_market (w b : Fin n → ℕ) (S : Finset (Fin (market w b).length)) :
    totalWeight (market w b) S = ∑ i ∈ S.map (toBidder w b), w i := by
  rw [Finset.sum_map]
  simp [totalWeight, market]
  rfl

theorem totalValue_market (w b : Fin n → ℕ) (S : Finset (Fin (market w b).length)) :
    totalValue (market w b) S = ∑ i ∈ S.map (toBidder w b), b i := by
  rw [Finset.sum_map]
  simp [totalValue, market]
  rfl

/-- **Exact knapsack auction allocation.** The bidders whose items the bottom-up dynamic program
selects on the market of public weights `w`, bids `b` and capacity `W`. -/
def winners (w b : Fin n → ℕ) (W : ℕ) : Finset (Fin n) :=
  (solve (market w b) W).ret.chosen.map (toBidder w b)

/-- The winners are feasible: their total weight is at most the capacity. -/
theorem winners_feasible (w b : Fin n → ℕ) (W : ℕ) : ∑ i ∈ winners w b W, w i ≤ W := by
  have h := (solve_correct (market w b) W).1
  rw [Feasible, totalWeight_market] at h
  exact h

/-- The reported value of the dynamic program is the winners' total bid. -/
theorem welfare_eq_value (w b : Fin n → ℕ) (W : ℕ) :
    (solve (market w b) W).ret.value = ∑ i ∈ winners w b W, b i := by
  rw [(solve_correct (market w b) W).2.1, totalValue_market]
  rfl

/-- **Welfare maximization.** Every feasible set of bidders has total bid at most that of the
winners. -/
theorem winners_optimal (w b : Fin n → ℕ) (W : ℕ) (T : Finset (Fin n))
    (hT : ∑ i ∈ T, w i ≤ W) : ∑ i ∈ T, b i ≤ ∑ i ∈ winners w b W, b i := by
  have hfeas : Feasible (market w b) W (T.map (ofBidder w b)) := by
    rw [Feasible, totalWeight_market, map_ofBidder_map_toBidder]
    exact hT
  have h := (solve_correct (market w b) W).2.2 _ hfeas
  rw [totalValue_market, map_ofBidder_map_toBidder, welfare_eq_value] at h
  exact h

/-- **Tie rule.** Among the welfare-maximizing feasible sets, the winners come first in the
later-index exclusion priority `LaterExcludedFirst`: if the winners include a bidder that another
optimal feasible set `T` excludes, then `T` includes a later-indexed bidder that the winners
exclude. The priority is fixed by the indices alone. -/
theorem winners_laterExcludedFirst (w b : Fin n → ℕ) (W : ℕ) (T : Finset (Fin n))
    (hT : ∑ i ∈ T, w i ≤ W) (hopt : ∑ i ∈ T, b i = ∑ i ∈ winners w b W, b i) :
    LaterExcludedFirst (winners w b W) T := by
  have hfeas : Feasible (market w b) W (T.map (ofBidder w b)) := by
    rw [Feasible, totalWeight_market, map_ofBidder_map_toBidder]
    exact hT
  have hval :
      totalValue (market w b) (T.map (ofBidder w b)) = (solve (market w b) W).ret.value := by
    rw [totalValue_market, map_ofBidder_map_toBidder, welfare_eq_value]
    exact hopt
  have h := (solve_laterExcludedFirst _ W _ hfeas hval).map (toBidder w b)
    (fun _ _ hac => hac)
  rwa [map_ofBidder_map_toBidder] at h

/-- **Characterization of the winners.** A feasible set is the set of winners exactly when it is
welfare-maximizing and comes first in the later-index exclusion priority among all
welfare-maximizing feasible sets. -/
theorem eq_winners_iff (w b : Fin n → ℕ) (W : ℕ) (S : Finset (Fin n)) :
    S = winners w b W ↔ ∑ i ∈ S, w i ≤ W ∧ (∀ T : Finset (Fin n), ∑ i ∈ T, w i ≤ W →
      ∑ i ∈ T, b i ≤ ∑ i ∈ S, b i) ∧
      ∀ T : Finset (Fin n), ∑ i ∈ T, w i ≤ W → ∑ i ∈ T, b i = ∑ i ∈ S, b i →
        LaterExcludedFirst S T := by
  constructor
  · rintro rfl
    exact ⟨winners_feasible w b W, winners_optimal w b W, winners_laterExcludedFirst w b W⟩
  · rintro ⟨hS, hopt, hfirst⟩
    have heq : ∑ i ∈ S, b i = ∑ i ∈ winners w b W, b i :=
      le_antisymm (winners_optimal w b W S hS) (hopt _ (winners_feasible w b W))
    exact eq_of_laterExcludedFirst (hfirst _ (winners_feasible w b W) heq.symm)
      (winners_laterExcludedFirst w b W S hS heq)

/-- **The dynamic program's decision, bidder by bidder from the last index down.** Bidder `k` wins
exactly when every welfare-maximizing feasible set that agrees with the winners on all later
bidders includes `k`: the program excludes `k` whenever such an optimal set excludes it. -/
theorem mem_winners_iff (w b : Fin n → ℕ) (W : ℕ) (k : Fin n) :
    k ∈ winners w b W ↔ ∀ T : Finset (Fin n), ∑ i ∈ T, w i ≤ W →
      ∑ i ∈ T, b i = ∑ i ∈ winners w b W, b i →
      (∀ j, k < j → (j ∈ T ↔ j ∈ winners w b W)) → k ∈ T := by
  constructor
  · intro hk T hT hopt hagree
    by_contra hkT
    obtain ⟨j, hjT, hjS, hkj⟩ := winners_laterExcludedFirst w b W T hT hopt k hk hkT
    exact hjS ((hagree j hkj).mp hjT)
  · intro h
    exact h _ (winners_feasible w b W) rfl (fun _ _ => Iff.rfl)

private theorem sum_update_of_not_mem (b : Fin n → ℕ) (i : Fin n) (r : ℕ)
    (S : Finset (Fin n)) (hi : i ∉ S) :
    ∑ j ∈ S, Function.update b i r j = ∑ j ∈ S, b j := by
  refine Finset.sum_congr rfl fun j hj => ?_
  have hji : j ≠ i := fun h => hi (h ▸ hj)
  simp [Function.update_of_ne hji]

private theorem sum_update_of_mem (b : Fin n → ℕ) (i : Fin n) (r : ℕ)
    (S : Finset (Fin n)) (hi : i ∈ S) :
    ∑ j ∈ S, Function.update b i r j = r + ∑ j ∈ S.erase i, b j := by
  rw [← Finset.add_sum_erase S _ hi, sum_update_of_not_mem b i r _ (by simp)]
  simp

/-- **Monotonicity.** If bidder `i` wins with bid `r`, it still wins with every larger bid `r'`,
the other bids fixed. -/
theorem mem_winners_mono {w b : Fin n → ℕ} {W : ℕ} {i : Fin n} {r r' : ℕ} (hr : r ≤ r')
    (hi : i ∈ winners w (Function.update b i r) W) :
    i ∈ winners w (Function.update b i r') W := by
  rcases Nat.eq_or_lt_of_le hr with rfl | hlt
  · exact hi
  by_contra hnot
  have h1 := winners_optimal w (Function.update b i r) W _
    (winners_feasible w (Function.update b i r') W)
  have h2 := winners_optimal w (Function.update b i r') W _
    (winners_feasible w (Function.update b i r) W)
  rw [sum_update_of_not_mem b i r _ hnot] at h1
  rw [sum_update_of_not_mem b i r' _ hnot, sum_update_of_mem b i r' _ hi] at h2
  rw [sum_update_of_mem b i r _ hi] at h1
  omega

/-- A fitting bidder wins by reporting one more than the sum of all bids in the original
profile `b`, holding the other reports fixed. -/
theorem mem_winners_of_large {w b : Fin n → ℕ} {W : ℕ} {i : Fin n} (hfit : w i ≤ W) :
    i ∈ winners w (Function.update b i (∑ j, b j + 1)) W := by
  by_contra hnot
  have hsingle := winners_optimal w (Function.update b i (∑ j, b j + 1)) W {i} (by simpa)
  rw [sum_update_of_not_mem b i _ _ hnot] at hsingle
  have hle : ∑ j ∈ winners w (Function.update b i (∑ j, b j + 1)) W, b j ≤ ∑ j, b j :=
    Finset.sum_le_sum_of_subset (Finset.subset_univ _)
  simp at hsingle
  omega

/-- A bidder heavier than the capacity never wins. -/
theorem not_mem_winners_of_lt {w b : Fin n → ℕ} {W : ℕ} {i : Fin n} (hW : W < w i) :
    i ∉ winners w b W := by
  intro hi
  have h := winners_feasible w b W
  have := Finset.single_le_sum (f := w) (fun _ _ => Nat.zero_le _) hi
  omega

/-- **Critical bid.** For a fitting bidder, the least natural-number bid at which the solver
selects it with the other bids of `b` fixed. A bidder heavier than the capacity never wins and
has critical bid `0` by convention. -/
def critical (w b : Fin n → ℕ) (W : ℕ) (i : Fin n) : ℕ :=
  if h : w i ≤ W then
    Nat.find (⟨_, mem_winners_of_large (b := b) h⟩ :
      ∃ r, i ∈ winners w (Function.update b i r) W)
  else 0

/-- The critical bid does not depend on the bidder's own bid. -/
theorem critical_update (w b : Fin n → ℕ) (W : ℕ) (i : Fin n) (r : ℕ) :
    critical w (Function.update b i r) W i = critical w b W i := by
  unfold critical
  split
  · simp only [Function.update_idem]
  · rfl

/-- **Threshold characterization.** A bidder that fits wins exactly when its bid is at least its
critical bid. -/
theorem mem_winners_update_iff {w b : Fin n → ℕ} {W : ℕ} {i : Fin n} (hfit : w i ≤ W) (r : ℕ) :
    i ∈ winners w (Function.update b i r) W ↔ critical w b W i ≤ r := by
  unfold critical
  simp only [hfit, dite_true]
  constructor
  · intro h
    exact Nat.find_min' _ h
  · intro h
    exact mem_winners_mono h (Nat.find_spec (⟨_, mem_winners_of_large (b := b) hfit⟩ :
      ∃ r, i ∈ winners w (Function.update b i r) W))

/-- **Critical payment.** Winners pay their critical bid; losers pay nothing. -/
def payment (w b : Fin n → ℕ) (W : ℕ) (i : Fin n) : ℕ :=
  if i ∈ winners w b W then critical w b W i else 0

/-- Under the reports `b`, a winning bidder `i` with true value `v` receives `v` minus its
critical payment, as an integer; a losing bidder receives zero utility. -/
def utility (v : ℕ) (w b : Fin n → ℕ) (W : ℕ) (i : Fin n) : ℤ :=
  if i ∈ winners w b W then (v : ℤ) - payment w b W i else 0

/-- A winner pays at most its bid. -/
theorem payment_le_bid {w b : Fin n → ℕ} {W : ℕ} {i : Fin n} (hi : i ∈ winners w b W) :
    payment w b W i ≤ b i := by
  have hfit : w i ≤ W := by
    by_contra h
    exact not_mem_winners_of_lt (Nat.lt_of_not_ge h) hi
  have hi' : i ∈ winners w (Function.update b i (b i)) W := by
    simpa only [Function.update_eq_self] using hi
  rw [payment, ite_eq_left_of_eq_true _ _ (eq_true hi)]
  exact (mem_winners_update_iff hfit (b i)).1 hi'

/-- **Truthfulness.** With winners paying their critical bids, no report `r` gives bidder `i`
with value `v` more utility than reporting `v`, whatever the other bids. -/
theorem truthful (w b : Fin n → ℕ) (W : ℕ) (i : Fin n) (v r : ℕ) :
    utility v w (Function.update b i r) W i ≤ utility v w (Function.update b i v) W i := by
  unfold utility payment
  simp only [critical_update]
  by_cases hfit : w i ≤ W
  · have hr := mem_winners_update_iff (b := b) hfit r
    have hv := mem_winners_update_iff (b := b) hfit v
    by_cases hwr : i ∈ winners w (Function.update b i r) W <;>
      by_cases hwv : i ∈ winners w (Function.update b i v) W <;>
      simp only [hwr, hwv, ite_true, ite_false]
    · exact le_rfl
    · have h1 := hr.1 hwr
      have h2 : ¬ critical w b W i ≤ v := fun h => hwv (hv.2 h)
      omega
    · have := hv.1 hwv
      omega
    · exact le_rfl
  · have hr := not_mem_winners_of_lt (b := Function.update b i r) (Nat.lt_of_not_ge hfit)
    have hv := not_mem_winners_of_lt (b := Function.update b i v) (Nat.lt_of_not_ge hfit)
    simp [hr, hv]

/-- **Individual rationality.** Truthful bidding gives nonnegative utility. -/
theorem utility_truthful_nonneg (w b : Fin n → ℕ) (W : ℕ) (i : Fin n) (v : ℕ) :
    0 ≤ utility v w (Function.update b i v) W i := by
  unfold utility
  split
  · rename_i h
    have := payment_le_bid h
    simp only [Function.update_self] at this
    omega
  · exact le_rfl

/-- **The dynamic program is pseudo-polynomial, not polynomial.** For a nonempty item list, no
bound `c * (Nat.log2 W + 1) ^ d`, polynomial in the bit length of the capacity `W`, dominates
the exact cost of `solve` at every capacity. -/
theorem solve_time_not_polynomial (items : List Item) (hn : items ≠ []) (c d : ℕ) :
    ∃ W, c * (W.log2 + 1) ^ d < (solve items W).time := by
  have hlim := (tendsto_pow_const_div_const_pow_of_one_lt d (one_lt_two (α := ℝ))).comp
    (Filter.tendsto_add_atTop_nat 1)
  have hpos : (0 : ℝ) < 1 / (2 * c + 2) := by positivity
  obtain ⟨k, hk⟩ := (hlim.eventually (gt_mem_nhds hpos)).exists
  simp only [Function.comp_apply, Nat.cast_add, Nat.cast_one] at hk
  rw [div_lt_div_iff₀ (by positivity) (by positivity), one_mul, pow_succ] at hk
  have hreal : ((c + 1) * (k + 1) ^ d : ℝ) < 2 ^ k := by nlinarith
  have hnat : (c + 1) * (k + 1) ^ d < 2 ^ k := by exact_mod_cast hreal
  refine ⟨2 ^ k, ?_⟩
  rw [Nat.log2_two_pow, solve_time]
  have hlen : 1 ≤ items.length := List.length_pos_iff.mpr hn
  have h1 : 2 ^ k + 1 ≤ items.length * (2 ^ k + 1) := Nat.le_mul_of_pos_left _ hlen
  have h2 : c * (k + 1) ^ d ≤ (c + 1) * (k + 1) ^ d :=
    Nat.mul_le_mul_right _ (Nat.le_succ c)
  omega

end Cslib.Algorithms.Lean.TimeM.Knapsack.Auction
