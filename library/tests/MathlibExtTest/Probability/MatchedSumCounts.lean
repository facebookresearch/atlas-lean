/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Probability.MatchedSumCounts
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Order.ConditionallyCompleteLattice.Indexed
import Mathlib.Data.Fintype.Order
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith

/-! # Extrema of sums and explicit distributions of matched sums -/

open Set Finset Real MathlibExt.Probability.Statistics.Measurement

namespace MatchedSumCountsTest

-- Jiří Lebl, Basic Analysis I, v6.3, §1.3, Exercise 1.3.7(a,b), p. 40, https://www.jirka.org/ra/.
-- Neither function is assumed to attain its extreme bounds.
example {D : Type*} [Nonempty D] (f g : D → ℝ) (hf : BddAbove (range f)) (hg : BddAbove (range g))
    (hf' : BddBelow (range f)) (hg' : BddBelow (range g)) :
    (⨆ i, f i + g i) ≤ (⨆ i, f i) + (⨆ i, g i) ∧ (⨅ i, f i) + (⨅ i, g i) ≤ ⨅ i, f i + g i :=
  ⟨ciSup_le (fun i ↦ add_le_add (le_ciSup hf i) (le_ciSup hg i)),
    le_ciInf (fun i ↦ add_le_add (ciInf_le hf' i) (ciInf_le hg' i))⟩

-- Opposite peaks on a two-point domain make both inequalities strict in the same example.
example : ∃ f g : Bool → ℝ, (⨆ i, f i + g i) < (⨆ i, f i) + (⨆ i, g i) ∧
    (⨅ i, f i) + (⨅ i, g i) < ⨅ i, f i + g i := by
  let f (i : Bool) : ℝ := if i then 1 else 0
  let g (i : Bool) : ℝ := if i then 0 else 1
  have h (i : Bool) : f i + g i = 1 := by cases i <;> norm_num [f,g]
  refine ⟨f,g,?_⟩; simp only [h, ciSup_const, ciInf_const]
  have h₁ := le_ciSup (Finite.bddAbove_range f) true
  have h₂ := le_ciSup (Finite.bddAbove_range g) false
  have h₃ := ciInf_le (Finite.bddBelow_range f) false
  have h₄ := ciInf_le (Finite.bddBelow_range g) true
  change 1 ≤ _ at h₁ h₂; change _ ≤ 0 at h₃ h₄; constructor <;> linarith

private def x : Fin 4 → ℝ := ![0, 0, 3, 8]
private def y : Fin 4 → ℝ := ![0, 2, 2, 5]

private lemma ord {n : ℕ} {a : Fin n → ℝ} (ha : Monotone a) : orderStatistic a = a := by
  funext i; simp [orderStatistic, Tuple.sort_eq_refl_iff_monotone.mpr ha]
private lemma ox : orderStatistic x = x := ord (Fin.monotone_iff_le_succ.mpr (by
  intro i; fin_cases i <;> norm_num [x]))
private lemma oy : orderStatistic y = y := ord (Fin.monotone_iff_le_succ.mpr (by
  intro i; fin_cases i <;> norm_num [y]))

private lemma one_hit : matchedSumCount x y 3 (Equiv.swap 1 3) = 1 := by
  rw [matchedSumCount, Finset.card_filter]
  simp only [Fin.sum_univ_succ]
  norm_num [Equiv.swap_apply_def, x, y]
private lemma three_hits : matchedSumCount x y 3 (Equiv.swap 0 2) = 3 := by
  rw [matchedSumCount, Finset.card_filter]
  simp only [Fin.sum_univ_succ]
  norm_num [Equiv.swap_apply_def, x, y]

-- Neither zero nor four is attainable, but every count from one through three is.
example (k : ℕ) : (∃ e, matchedSumCount x y 3 e = k) ↔ 1 ≤ k ∧ k ≤ 3 := by
  constructor
  · rintro ⟨e,he⟩
    have hcap : k ≤ 4 := he ▸ (card_le_univ _).trans_eq (Fintype.card_fin 4)
    have H := (exists_matchedSumCount_eq_iff x y 3 hcap).mp ⟨e,he⟩
    rw [ox,oy] at H
    constructor
    · by_contra! h; have hk : k = 0 := by omega
      have h' := H.2 1 2 (by simp [hk]); norm_num [x,y] at h'
    · by_contra! h; have hk : k = 4 := by omega
      have h' := H.1 0 3 (by simp [hk]); norm_num [x,y] at h'
  · rintro ⟨hl,hu⟩; exact exists_matchedSumCount_between x y 3 _ _
      (one_hit.trans_le hl) (hu.trans_eq three_hits.symm)

-- The third-smallest sum can be at most t iff 3 ≤ t, and can be strictly above t iff t < 8.
example (t : ℝ) : ((∃ e : Equiv.Perm (Fin 4), orderStatistic (fun i ↦ x i + y (e i)) 2 ≤ t) ↔
    3 ≤ t) ∧ ((∃ e : Equiv.Perm (Fin 4), t < orderStatistic (fun i ↦ x i + y (e i)) 2) ↔
    t < 8) := by
  obtain ⟨hl,hu⟩ := matchedSum_orderStatistic_thresholds x y (2 : Fin 4) t
  rw [hl,hu,ox,oy]
  constructor
  · constructor
    · intro h; simpa [x,y] using h 2 0 (by decide)
    · intro h i j hij
      fin_cases i <;> fin_cases j <;> norm_num at hij <;> norm_num [x,y] <;> linarith
  · constructor
    · intro h; have H := h 2 3 (by decide); norm_num [x,y] at H; exact H
    · intro h i j hij
      fin_cases i <;> fin_cases j <;> norm_num at hij <;> norm_num [x,y] <;> linarith

-- Count paired sums in their original (unsorted) order, with a tie at the threshold.
example : let z : Fin 3 → ℝ := ![7, 0, 3]
    let w : Fin 3 → ℝ := ![2, 4, 1]
    matchedSumCount z w 4 (Equiv.swap 0 1) = 2 := by
  intro z w; rw [matchedSumCount, Finset.card_filter]
  simp only [Fin.sum_univ_succ]
  norm_num [Equiv.swap_apply_def, z,w]

-- The nonempty converse constructs a pairing just from the two diagonal tests.
example : ∃ e, matchedSumCount x y 3 e = 3 := by
  apply (exists_matchedSumCount_eq_iff x y 3 (by decide : 3 ≤ 4)).mpr
  rw [ox,oy]; constructor <;> intro i j hij <;>
    fin_cases i <;> fin_cases j <;> norm_num at hij <;> norm_num [x,y]

-- With no observations the only candidate count (zero) is realized at every threshold.
example (x y : Fin 0 → ℝ) (t : ℝ) : ∃ e, matchedSumCount x y t e = 0 := by
  apply (exists_matchedSumCount_eq_iff x y t le_rfl).mpr
  exact ⟨fun i ↦ Fin.elim0 i, fun i ↦ Fin.elim0 i⟩

end MatchedSumCountsTest
