/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Data.Finset.Lattice.Fold
public import Mathlib.Data.Fintype.Basic
import Mathlib.Tactic

/-! # Clearance availability with strategic waiting and fixed posted prices -/

@[expose] public noncomputable section
namespace MathlibExt.GameTheory.MarkdownAvailability
open Finset

/-- **Gross receipts per potential customer.** A seller posts price $H$ today and $L<H$
later. A customer waiting for the sale finds a unit with probability $q$, independently
of its own choice. A customer may abstain. The customer buys today when the immediate surplus
$v-H$ is nonnegative and at least the expected clearance surplus $q(v-L)$; otherwise a customer
with value at least $L$ waits rather than abstaining, even at equality, and buys if served; below
$L$ the customer abstains. There is no common stock constraint beyond the committed
service probability.

Source: Karlin and Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' 13 December 2016 edition, Exercise 2.13, p. 52, models sales under
uncertain demand. The two-price strategic waiting decision is defined here. -/
def receipts (H L v q : ℝ) := if H ≤ v ∧ q * (v - L) ≤ v - H then H else if L ≤ v then q * L else 0

/-- **Finite search and all optimal clearance probabilities.** Assume $0<L<H$.
For finitely many customers with fixed values and nonnegative weights, it suffices to
compare zero, one and the ratios
$(v-H)/(v-L)$ for all customers able to pay the high price. The best revenue on this
finite list is the global maximum over all service probabilities. For an arbitrary legal
$q$, let $e$ be the first listed probability weakly above it. Then $q$ is globally
optimal exactly when $e$ is optimal on the list and either $e=q$ or the total weight
of customers waiting and willing to pay the low price at $q$ is zero. Values coinciding
with either price and zero customer weights are admitted.

Source: Karlin and Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' 13 December 2016 edition, Exercise 2.13, p. 52, gives a sales setting.
The markdown thresholds and exact plateau condition are proved here. -/
theorem best {I : Type*} [Fintype I] (v w : I → ℝ) (H L : ℝ) (low : 0 < L) (gap : L < H)
    (nn : ∀ i, 0 ≤ w i) :
    let rate := fun i => (v i - H) / (v i - L)
    let E := insert 0 (insert 1 ((univ.filter fun i => H ≤ v i).image rate))
    let R := fun q => ∑ i, w i * receipts H L (v i) q
    let waiting := fun q => ∑ i, if L ≤ v i ∧ ¬(H ≤ v i ∧ q * (v i - L) ≤ v i - H) then w i else 0
    ∃ z, IsGreatest (R '' (E : Set ℝ)) z ∧ IsGreatest (R '' Set.Icc (0 : ℝ) 1) z ∧
      ∀ q ∈ Set.Icc (0 : ℝ) 1, ∃ e ∈ E, q ≤ e ∧ (∀ t ∈ E, q ≤ t → e ≤ t) ∧
        R e - R q=(e - q) * L * waiting q ∧ (R q=z ↔ R e=z ∧ (e=q ∨ waiting q=0)) := by
  classical
  intro rate E R waiting
  have erange t (ht : t ∈ E) : t ∈ Set.Icc (0 : ℝ) 1 := by
    rcases mem_insert.mp ht with rfl|mem
    · constructor <;> norm_num
    · rcases mem_insert.mp mem with rfl|img
      · constructor <;> norm_num
      · obtain ⟨i, im, rfl⟩ := mem_image.mp img; have h := (mem_filter.mp im).2
        exact ⟨div_nonneg (sub_nonneg.mpr h) (by linarith),
          (div_le_one (by linarith)).2 (by linarith)⟩
  have nextPt q (hq : q ∈ Set.Icc (0 : ℝ) 1) : ∃ e ∈ E, q ≤ e ∧ (∀ t ∈ E, q ≤ t → e ≤ t) ∧
      R e - R q=(e - q) * L * waiting q := by
    let S := E.filter fun t => q ≤ t
    have one : (1 : ℝ) ∈ S := mem_filter.mpr ⟨mem_insert_of_mem (mem_insert_self ..), hq.2⟩
    obtain ⟨e, em, least⟩ := exists_min_image S id ⟨1, one⟩
    obtain ⟨inE, qe⟩ := mem_filter.mp em
    have least' t (m : t ∈ E) (ge : q ≤ t) : e ≤ t := least t (mem_filter.mpr ⟨m, ge⟩)
    refine ⟨e, inE, qe, least', ?_⟩
    have same i (vi : H ≤ v i) : e * (v i - L) ≤ v i - H ↔ q * (v i - L) ≤ v i - H := by
      have pos : 0 < v i - L := by linarith
      rw [← le_div_iff₀ pos,← le_div_iff₀ pos]; constructor
      · exact fun z => qe.trans z
      · exact fun z => least' (rate i) (mem_insert_of_mem (mem_insert_of_mem
            (mem_image.mpr ⟨i, mem_filter.mpr ⟨mem_univ _, vi⟩, rfl⟩))) z
    dsimp [R, waiting]; rw [← sum_sub_distrib, mul_sum]; apply sum_congr rfl; intro i _
    dsimp [receipts]; by_cases vi : H ≤ v i
    · by_cases early : q * (v i - L) ≤ v i - H
      · have atE := (same i vi).2 early; simp [vi, early, atE]
      · have atE := mt (same i vi).1 early; simp [vi, early, atE, gap.le.trans vi]; ring
    · by_cases affordable : L ≤ v i <;> simp [vi, affordable]; ring
  obtain ⟨x, xm, bestX⟩ := exists_max_image E R (insert_nonempty ..)
  have cmp q (h : q ∈ Set.Icc (0 : ℝ) 1) : R q ≤ R x := by
    obtain ⟨e, em, qe, _, d⟩ := nextPt q h
    have nz : 0 ≤ waiting q := sum_nonneg (fun i _ => by split_ifs <;> simp [nn])
    linarith [bestX e em, mul_nonneg (mul_nonneg (sub_nonneg.mpr qe) low.le) nz]
  refine ⟨R x,⟨⟨x, xm, rfl⟩, by rintro _ ⟨t, tm, rfl⟩; exact bestX t tm⟩,
    ⟨⟨x, erange x xm, rfl⟩, by rintro _ ⟨t, tm, rfl⟩; exact cmp t tm⟩, ?_⟩
  intro q ql; obtain ⟨e, em, qe, least, d⟩ := nextPt q ql; refine ⟨e, em, qe, least, d, ?_⟩
  constructor
  · intro opt; have nnw : 0 ≤ waiting q := sum_nonneg (fun i _ => by split_ifs <;> simp [nn])
    have bill := mul_nonneg (mul_nonneg (sub_nonneg.mpr qe) low.le) nnw
    have win : R e=R x := le_antisymm (bestX e em) (by linarith)
    refine ⟨win, ?_⟩; by_contra! bad; have ep := lt_of_le_of_ne qe (Ne.symm bad.1)
    have wpos := lt_of_le_of_ne nnw (Ne.symm bad.2)
    nlinarith [mul_pos (mul_pos (sub_pos.mpr ep) low) wpos]
  · rintro ⟨win, eq|zero⟩
    · rwa [← eq]
    · rw [zero, mul_zero] at d; linarith

end MathlibExt.GameTheory.MarkdownAvailability
