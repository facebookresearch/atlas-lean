/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Analysis.Approximation.AdditiveTableFit
import Mathlib.Data.Fin.VecNotation
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith

/-! # Bounded arithmetic and witnesses for additive table approximation -/

open Set Finset Real

namespace AdditiveTableFitTest

-- Jiří Lebl, Basic Analysis I, v6.3, §1.3, Exercise 1.3.8(a,b), p. 40, https://www.jirka.org/ra/.
-- The same explicit bounds work even if the domain is empty.
example {D : Type*} (f g : D → ℝ) (α : ℝ) (hf : ∃ B, ∀ d, |f d| ≤ B)
    (hg : ∃ B, ∀ d, |g d| ≤ B) :
    (∃ B, ∀ d, |α * f d| ≤ B) ∧ (∃ B, ∀ d, |f d + g d| ≤ B) := by
  obtain ⟨A,hA⟩ := hf; obtain ⟨B,hB⟩ := hg
  exact ⟨⟨|α| * A, fun d ↦ (abs_mul ..).le.trans (mul_le_mul_of_nonneg_left (hA d) (abs_nonneg _))⟩,
    ⟨A+B, fun d ↦ (abs_add_le ..).trans (add_le_add (hA d) (hB d))⟩⟩

-- The diagonal entries are −1, the next row down in each cyclic column is +1.
private def x : Fin 3 → Fin 3 → ℝ := ![![-1,0,1], ![1,-1,0], ![0,1,-1]]
private def row (k : ℕ) : Fin 3 := ⟨k % 3, Nat.mod_lt _ (by decide)⟩
private lemma entry_bound (i j : Fin 3) : |x i j| ≤ 1 := by
  fin_cases i <;> fin_cases j <;> norm_num [x]

-- Every rectangular contrast is ≤3 in absolute value, yet budget 3/4 fails on the
-- cycle through all three rows and columns: its alternating sum is 6.
example : (∀ i k j c, |x i j + x k c - x i c - x k j| ≤ 3) ∧
    ¬ HasAdditiveTableFit (fun i j ↦ x i j - 3/4) (fun i j ↦ x i j + 3/4) := by
  constructor
  · intro i k j c; fin_cases i <;> fin_cases k <;> fin_cases j <;> fin_cases c <;> norm_num [x]
  · intro h
    have H := (hasAdditiveTableFit_iff_cycles _ _).mp h 3 row row (by rfl)
    norm_num [sum_range_succ, row, x] at H

-- Even the single rectangle on rows 0, 1 and columns 0, 1 rules out an exact additive fit.
example : ¬ HasAdditiveTableFit x x := by
  intro fit
  have bad := (hasAdditiveTableFit_self_iff_rectangles x).mp fit 0 1 0 1
  norm_num [x] at bad

-- Computing the supremum in the weighted theorem (all weights one) gives least error 1.
example : IsLeast {r : ℝ | 0 ≤ r ∧ ∃ a b : Fin 3 → ℝ, ∀ i j, |a i + b j - x i j| ≤ r} 1 := by
  let D := insert (0 : ℝ) {d | ∃ (n : ℕ) (i j : ℕ → Fin 3), 0 < n ∧ i n = i 0 ∧
    d = (∑ s ∈ range n, (x (i (s+1)) (j s) - x (i s) (j s))) / ((n : ℝ)*2)}
  have hm : (1 : ℝ) ∈ D := by
    refine Or.inr ⟨3,row,row,by decide,rfl,?_⟩; norm_num [sum_range_succ, row, x]
  have hu : (1 : ℝ) ∈ upperBounds D := by
    rintro d (rfl | ⟨n,i,j,hn,_,rfl⟩)
    · norm_num
    · apply (div_le_one (by positivity)).mpr
      calc _ ≤ ∑ _s ∈ range n, (2 : ℝ) := sum_le_sum (fun s _ ↦ by
             linarith [(abs_le.mp (entry_bound (i (s+1)) (j s))).2,
               (abs_le.mp (entry_bound (i s) (j s))).1])
        _ = _ := by simp [nsmul_eq_mul]
  have hs : sSup D = 1 := (show IsGreatest D 1 from ⟨hm,hu⟩).csSup_eq
  have H := isLeast_weighted_additive_table_error x (fun _ _ ↦ 1) (by norm_num)
  simp only [one_add_one_eq_two, sum_const, card_range, nsmul_eq_mul, mul_one] at H
  have H' := H (show BddAbove D from ⟨1,hu⟩)
  change IsLeast _ (sSup D) at H'; simpa only [hs] using H'

-- Nonuniform weights on a checkerboard: the two diagonal budgets are twice the off-diagonal
-- budgets. The closed two-step walk forces error scale ≥2/3, realized by the constant −1/3.
example (r : ℝ) : (∃ a b : Bool → ℝ, ∀ i j,
    |a i + b j - (if i = j then (1 : ℝ) else -1)| ≤ r * (if i = j then 2 else 1)) ↔ 2/3 ≤ r := by
  constructor
  · rintro ⟨a,b,h⟩
    have A := (abs_le.mp (h true true)).1; have B := (abs_le.mp (h false false)).1
    have C := (abs_le.mp (h true false)).2; have D := (abs_le.mp (h false true)).2
    norm_num at A B C D; linarith
  · intro hr; refine ⟨fun _ ↦ -1/3, fun _ ↦ 0, fun i j ↦ ?_⟩
    cases i <;> cases j <;> norm_num <;> linarith

-- This unbounded table has exact row-plus-column structure. In particular the rectangle
-- criterion and the quantitative rectangle estimate need no boundedness of the entries.
example : let z := fun i j : ℝ ↦ i^2 - j^3
    HasAdditiveTableFit z z ∧ ∃ (a b : ℝ → ℝ), ∀ i j, |a i + b j - z i j| ≤ 0 := by
  intro z
  have rect (i k j c : ℝ) : z i j + z k c = z i c + z k j := by dsimp [z]; ring
  refine ⟨(hasAdditiveTableFit_self_iff_rectangles z).mpr rect, ?_⟩
  have H := exists_additive_fit_of_rectangle_bound z (D := 0) (fun i k j c ↦ by
    have := rect i k j c; rw [show z i j + z k c - z i c - z k j = 0 by linarith]; simp)
  simpa using H

-- The reverse cycle implication allows bands of arbitrary widths, including equality.
example {I J : Type*} [Nonempty I] [Nonempty J] (l u : I → J → ℝ)
    (hl : ∀ i j, l i j ≤ 0) (hu : ∀ i j, 0 ≤ u i j) : HasAdditiveTableFit l u := by
  apply (hasAdditiveTableFit_iff_cycles l u).mpr
  intro n i j _; exact sum_nonpos (fun s _ ↦ sub_nonpos.mpr ((hl _ _).trans (hu _ _)))

-- Infinitely many checkerboards approach amplitudes 1 from below. Error 1 is attained
-- even though every single entry of the zero approximation has absolute error strictly below 1.
private abbrev Level := Set.Ioo (0 : ℝ) 1
private def family (p : Level × Bool) (j : Bool) : ℝ := if p.2 = j then p.1.val else -p.1.val

example : (∀ i j, |family i j| < 1) ∧
    IsLeast {r : ℝ | ∃ (a : Level × Bool → ℝ) (b : Bool → ℝ),
      ∀ i j, |a i + b j - family i j| ≤ r} 1 := by
  have hb (i : Level × Bool) (j : Bool) : |family i j| < 1 := by
    unfold family; split_ifs <;> simpa [abs_of_pos i.1.2.1] using i.1.2.2
  refine ⟨hb, ⟨⟨0,0,fun i j ↦ by simpa using (hb i j).le⟩, ?_⟩⟩
  rintro r ⟨a,b,h⟩
  have hr (t : Level) : (t : ℝ) ≤ r := by
    have A := (abs_le.mp (h (t,true) true)).1; have B := (abs_le.mp (h (t,false) false)).1
    have C := (abs_le.mp (h (t,true) false)).2; have D := (abs_le.mp (h (t,false) true)).2
    norm_num [family] at A B C D
    linarith
  by_contra! hlt
  let t := (max 0 r + 1)/2
  have hm : max 0 r < 1 := max_lt (by norm_num) hlt
  have ht : t ∈ Set.Ioo (0 : ℝ) 1 := by
    dsimp [t]; constructor <;> linarith [le_max_left (0 : ℝ) r]
  have H := hr ⟨t,ht⟩; change t ≤ r at H
  dsimp [t] at H; linarith [le_max_right (0 : ℝ) r]

end AdditiveTableFitTest
