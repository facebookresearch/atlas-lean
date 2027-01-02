/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Finset.Max
public import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic

/-! # Assignment prices along a group-price ray -/

@[expose] public noncomputable section
namespace MathlibExt.GameTheory.GroupPriceBreakpoints

open Finset

/-- **Change in the assignment price objective.** Raise prices of $k$ items by $t≥0$ each.
For each buyer $i$, $a_i$ is its best original net value inside the group and $b_i$ its best
outside (including a zero outside option when appropriate). The buyer's indirect utility
becomes $\max(a_i-t,b_i)$. The change in total posted prices plus total indirect utility is
$kt-\sum_i\min(t,\max(0,a_i-b_i))$. This formula permits tied demands.

Source: Karlin and Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' 13 December 2016 edition, §17.4, p. 305, uses net values in defining buyer
demand. The common price-rise objective is defined here. -/
def change {I : Type*} [Fintype I] (k : ℕ) (g : I → ℝ) (t : ℝ) := k * t-∑ i, min t (g i)

/-- **Exact group price change from the two best offers.** The positive part of the gap
between a buyer's inside and outside offers is the largest possible indirect-utility loss
along the price ray. The loss is the smaller of that gap and the rise $t$. Summing the
buyer effects and increasing the selected item prices gives exactly the change objective.

Source: Karlin and Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' 13 December 2016 edition, §17.4 and Theorem 17.4.1, p. 305, concern an
ascending price auction. The grouped-change identity is proved here. -/
theorem price_change {I : Type*} [Fintype I] (a b : I → ℝ) (k : ℕ) (t : ℝ) (nt : 0 ≤ t) :
    k * t + (∑ i, max (a i - t) (b i)) - (∑ i, max (a i) (b i)) =
      change k (fun i => max 0 (a i - b i)) t := by
  have id (i) : max (a i - t) (b i) - max (a i) (b i) = -min t (max 0 (a i - b i)) := by
    simp only [max_def, min_def]; split_ifs <;> linarith
  dsimp [change]; have eq := sum_congr (rfl : (univ : Finset I)=univ) (fun i _ => id i)
  rw [sum_sub_distrib, sum_neg_distrib] at eq; linarith

private theorem counts {I : Type*} [Fintype I] (P : I → Prop) [DecidablePred P] (x : ℝ) :
    (∑ i, if P i then x else 0) = ((univ.filter P).card : ℝ) * x := by
  rw [← sum_filter, sum_const, nsmul_eq_mul]

/-- **All optimal common price rises.** Among $t≥0$, a specified $t$ minimizes the price objective
exactly when at most $k$ buyers have gap strictly greater than $t$ and, if $t>0$, at least $k$ have
gap greater than or equal to $t$. A flat interval of optimal steps can lie between consecutive
distinct gaps; at zero only the strict count matters. Empty buyer sets and $k=0$ are permitted. The
gaps used for a price increase are the nonnegative gaps in `price_change`.

Source: Karlin and Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' 13 December 2016 edition, §17.4, p. 305, describes changing assignment prices.
The full group-price minimizer test is proved here. -/
theorem optimal {I : Type*} [Fintype I] (g : I → ℝ) (k : ℕ) (t : ℝ) (nt : 0 ≤ t) :
    (∀ s : ℝ, 0 ≤ s → change k g t ≤ change k g s) ↔
      (univ.filter (fun i => t < g i)).card ≤ k ∧
      (0 < t → k ≤ (univ.filter (fun i => t ≤ g i)).card) := by
  classical
  let A := univ.filter (fun i => t < g i); let B := univ.filter (fun i => t ≤ g i)
  have diff (s) : change k g s - change k g t =
      (k : ℝ) * (s - t)-∑ i, (min s (g i) - min t (g i)) := by
    dsimp [change]; rw [sum_sub_distrib]; ring
  constructor
  · intro best; constructor
    · obtain ⟨s, gt, no⟩ : ∃ s : ℝ, t < s ∧ ∀ i, t < g i → s ≤ g i := by
        by_cases ne : A.Nonempty
        · obtain ⟨i, mem, lo⟩ := exists_min_image A g ne
          exact ⟨g i, (mem_filter.mp mem).2, fun j h => lo j (mem_filter.mpr ⟨mem_univ _, h⟩)⟩
        · exact ⟨t + 1, by linarith, fun i h => (ne ⟨i, mem_filter.mpr ⟨mem_univ _, h⟩⟩).elim⟩
      have id (i) : min s (g i) - min t (g i) = if t < g i then s - t else 0 := by
        by_cases h : t < g i <;> grind [no i]
      have d := diff s; simp_rw [id, counts] at d; have h := best s (nt.trans gt.le)
      change _ = _- (A.card : ℝ) * (s - t) at d; change A.card ≤ k
      exact_mod_cast (le_of_mul_le_mul_right (a := s - t) (by linarith) (sub_pos.mpr gt) :
         (A.card : ℝ) ≤ k)
    · intro pos
      let C := univ.filter (fun i => g i < t)
      obtain ⟨s, ns, gt, no⟩ : ∃ s : ℝ, 0 ≤ s ∧ s < t ∧ ∀ i, g i < t → g i ≤ s := by
        by_cases ne : C.Nonempty
        · obtain ⟨i, mem, hi⟩ := exists_max_image C g ne
          exact ⟨max 0 (g i), le_max_left .., max_lt pos (mem_filter.mp mem).2,
            fun j h => (hi j (mem_filter.mpr ⟨mem_univ _, h⟩)).trans (le_max_right ..)⟩
        · exact ⟨0, le_rfl, pos, fun i h => (ne ⟨i, mem_filter.mpr ⟨mem_univ _, h⟩⟩).elim⟩
      have id (i) : min s (g i) - min t (g i) = if t ≤ g i then s - t else 0 := by
        by_cases h : t ≤ g i <;> grind [no i]
      have d := diff s; simp_rw [id, counts] at d; have h := best s ns
      change _ = _ - (B.card : ℝ) * (s - t) at d; change k ≤ B.card
      exact_mod_cast (le_of_mul_le_mul_right (a := t - s) (by linarith) (sub_pos.mpr gt) :
         (k : ℝ) ≤ B.card)
  · rintro ⟨right, left⟩ s ns; have d := diff s
    rcases le_total t s with le|le
    · have cmp (i) : min s (g i) - min t (g i) ≤ if t < g i then s - t else 0 := by
        split_ifs <;> grind
      have h := sum_le_sum (s := univ) fun i _ => cmp i; rw [counts] at h
      have c : (A.card : ℝ) ≤ k := by exact_mod_cast right
      change _ ≤ (A.card : ℝ) * (s - t) at h
      linarith [mul_le_mul_of_nonneg_right c (sub_nonneg.mpr le)]
    · by_cases eq : s=t
      · rw [eq]
      have cmp (i) : min s (g i) - min t (g i) ≤ if t ≤ g i then s - t else 0 := by
        split_ifs <;> grind
      have h := sum_le_sum (s := univ) fun i _ => cmp i; rw [counts] at h
      have c : (k : ℝ) ≤ B.card := by exact_mod_cast left (ns.trans_lt (lt_of_le_of_ne le eq))
      change _ ≤ (B.card : ℝ) * (s - t) at h
      linarith [mul_le_mul_of_nonpos_right c (sub_nonpos.mpr le)]

end MathlibExt.GameTheory.GroupPriceBreakpoints
