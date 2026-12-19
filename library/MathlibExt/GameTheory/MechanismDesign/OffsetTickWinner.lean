/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Tactic

/-! # Winners under a uniformly translated auction price grid -/

@[expose] public noncomputable section
namespace MathlibExt.GameTheory.OffsetTickWinner
open Finset MeasureTheory

/-- **Priority winner in the top price bucket.** Bidders run in priority order from index
zero to $n-1$. Write $g_i$ for the nonnegative distance of bid $i$ below the largest bid.
Use a tick width $w>0$ and translate its common grid uniformly. Equivalently the top bucket
contains the bids with gap strictly less than a uniform depth $d$ in $(0,w]$. This fixes
which bucket contains a bid exactly on its lower boundary. Among bids in the top bucket,
the first one wins. Only the marginal bidder lottery is considered, not payments.

Source: Karlin and Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' 13 December 2016 edition, Definition 14.2.2, p. 237, assigns a single item
to a highest bid. The shifted-bucket priority allocation is defined here. -/
def Wins (g : ℕ → ℝ) (w d : ℝ) (i : ℕ) := d ∈ Set.Ioc 0 w ∧ g i < d ∧ ∀ j < i, d ≤ g j

private def level (g : ℕ → ℝ) (w : ℝ) : ℕ → ℝ
  | 0 => w
  | i + 1 => min (level g w i) (g i)

private theorem below (g : ℕ → ℝ) (w d : ℝ) (i : ℕ) :
    d ≤ level g w i ↔ d ≤ w ∧ ∀ j < i, d ≤ g j := by
  induction i with
  | zero => simp [level]
  | succ i ih =>
    rw [level, le_min_iff, ih]; constructor
    · rintro ⟨⟨dw, prev⟩, last⟩; refine ⟨dw, fun j hj => ?_⟩
      rcases lt_or_eq_of_le (Nat.lt_succ_iff.mp hj) with h|rfl
      · exact prev _ h
      · exact last
    · rintro ⟨dw, all⟩; exact ⟨⟨dw, fun j h => all j (by omega)⟩, all i (by omega)⟩

/-- **Exact winning probabilities and loss from price rounding.** Before bidder $i$ let
$L_i$ be the smallest earlier gap, starting with the tick width $L_0=w$. The winning
probability is $(L_i-L_{i+1})/w$: only bidders that strictly lower the running level can
win. These probabilities sum to one whenever some bid has gap zero. The expected shortfall
from the unrounded highest bid is the sum of each gap times its probability. It is strictly
less than one tick, and is positive exactly when a bidder with a positive gap strictly lowers
the running level. Equal gaps confer no probability on the later tied bidder.

Source: Karlin and Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' 13 December 2016 edition, Definition 14.2.2, p. 237, gives the highest-bid
allocation. The randomly translated tick lottery and its bid shortfall are proved here. -/
theorem lottery (n : ℕ) (g : ℕ → ℝ) (w : ℝ) (pw : 0 < w) (nn : ∀ i < n, 0 ≤ g i)
    (top : ∃ i < n, g i = 0) :
    let L := fun i => (List.range i).foldl (fun z j => min z (g j)) w
    let p := fun i => volume.real {d | Wins g w d i}/w
    (∀ i < n, p i=(L i - L (i + 1)) / w ∧ (0 < p i ↔ g i < L i)) ∧
      (∑ i ∈ range n, p i)=1 ∧ (∑ i ∈ range n, g i * p i) < w ∧
      (0 < ∑ i ∈ range n, g i * p i ↔ ∃ i < n, 0 < g i ∧ g i < L i) := by
  intro L p
  have lv i : L i=level g w i := by
    induction i with
    | zero => rfl
    | succ i ih => dsimp [L] at ih ⊢; rw [List.range_succ, List.foldl_append]
                   exact congrArg (min · (g i)) ih
  have bound i : level g w i ≤ w := ((below g w _ i).1 le_rfl).1
  have term i (hi : i < n) :
      p i=(level g w i - level g w (i + 1)) / w ∧ (0 < p i ↔ g i < level g w i) := by
    have eq : {d | Wins g w d i}=Set.Ioc (g i) (level g w i) := by
      ext d; simp only [Set.mem_ofPred_eq, Wins, Set.mem_Ioc, below]; have z := nn i hi; grind
    dsimp [p]; rw [eq, Real.volume_real_Ioc, level, div_pos_iff_of_pos_right pw]
    constructor
    · congr 1
      rcases le_total (g i) (level g w i) with h | h <;> simp [min_eq_left h, min_eq_right h,
        max_eq_left (sub_nonneg.mpr h), max_eq_right (sub_nonpos.mpr h)]
    · simp [sub_pos]
  have pn i (hi : i < n) : 0 ≤ p i := by dsimp [p, Measure.real]; positivity
  obtain ⟨t, ht, zt⟩ := top
  have endL : level g w n=0 := by
    have ⟨_, pre⟩ := (below g w _ n).1 le_rfl
    exact le_antisymm ((pre _ ht).trans_eq zt) ((below g w _ n).2 ⟨pw.le, nn⟩)
  have total : (∑ i ∈ range n, p i)=1 := by
    rw [sum_congr rfl (fun i h => (term i (mem_range.mp h)).1),← sum_div]
    have z := sum_range_sub (fun i => level g w i) n
    have neg : (∑ i ∈ range n, (level g w i - level g w (i + 1)))=w := by
      rw [sum_sub_distrib] at z ⊢; rw [endL] at z; change _=0 - w at z; linarith
    rw [neg, div_self pw.ne']
  have any : ∃ i ∈ range n, 0 < p i := by
    by_contra! no; have h := sum_nonpos no; linarith
  refine ⟨fun i h => by rw [lv, lv]; exact term i h, total, ?_, ?_⟩
  · have one i (h : i ∈ range n) : g i * p i ≤ w * p i := by
      rcases (pn i (mem_range.mp h)).eq_or_lt with z|z
      · rw [← z]; simp
      · exact mul_le_mul_of_nonneg_right
          (((term i (mem_range.mp h)).2.mp z).le.trans (bound i)) z.le
    obtain ⟨i, hi, pi⟩ := any
    have lt := mul_lt_mul_of_pos_right (((term i (mem_range.mp hi)).2.mp pi).trans_le (bound i)) pi
    have z := sum_lt_sum one ⟨i, hi, lt⟩; rwa [← mul_sum, total, mul_one] at z
  · rw [sum_pos_iff_of_nonneg (fun i h =>
      mul_nonneg (nn i (mem_range.mp h)) (pn i (mem_range.mp h)))]
    simp only [mem_range, lv]; constructor
    · rintro ⟨i, h, hi⟩
      have posg : 0 < g i := by
        by_contra! z; exact (mul_nonpos_of_nonpos_of_nonneg z (pn i h)).not_gt hi
      have posp : 0 < p i := by
        by_contra! z; exact (mul_nonpos_of_nonneg_of_nonpos (nn i h) z).not_gt hi
      exact ⟨i, h, posg, (term i h).2.mp posp⟩
    · rintro ⟨i, h, gi, low⟩; exact ⟨i, h, mul_pos gi ((term i h).2.mpr low)⟩

end MathlibExt.GameTheory.OffsetTickWinner
