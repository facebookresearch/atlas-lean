/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Tactic

/-! # Cost of a uniform discount for bringing invoices forward -/

@[expose] public noncomputable section
namespace MathlibExt.GameTheory.InvoiceAcceleration
open Finset

/-- **A fractional early-payment order.** Buyer $i$ has face amount $a_i$ outstanding
and requires discount $r_i$ per unit accelerated. At common cutoff $m$, accelerate
all cheaper invoices, a common fraction $t$ at the cutoff, and none above. Buyers at
indifference permit any specified fraction. Discount cost refers to the amount waived,
not the present value of the remaining receivable.

Source: Karlin and Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' 13 December 2016 edition, Definition 15.3.1, p. 269, considers aggregate
value. The early-payment allocation at a marginal discount is defined here. -/
def order (a r m t : ℝ) := if r < m then a else if r=m then t * a else 0

/-- **Uniformity premium at a prescribed volume of early payments.** Assume a finite
portfolio of nonnegative invoice capacities and required discounts. A positive-capacity
buyer lies at cutoff $m$ and $0<t≤1$ of each marginal invoice is accelerated. Fix the
target at this order's total volume $Q$. Among orders at that volume, the least uniform
rate is exactly $m$, costing $mQ$. If discounts may instead equal each buyer's own rate,
the saving is the cheap invoices' full capacity times their rate shortfalls, summed over
them. Every minimizing order must fill all cheaper buyers and use no dearer buyers, with
arbitrary splitting of the remaining volume at ties. Positive volume at the margin is
essential for the claim that no smaller uniform rate works.

Source: Karlin and Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' 13 December 2016 edition, Definition 15.3.1, p. 269, describes social
value. The two discount bills and all least-cost allocations are proved here. -/
theorem discountGap {I : Type*} [Fintype I] (a r : I → ℝ) (size : ∀ i, 0 ≤ a i)
    (rate : ∀ i, 0 ≤ r i) (m t : ℝ) (part : t ∈ Set.Ioc 0 1) (atM : ∃ i, r i = m ∧ 0 < a i) :
    let X := fun i => order (a i) (r i) m t; let Q := ∑ i, X i
    let ok := fun x : I → ℝ => (∀ i, x i ∈ Set.Icc 0 (a i)) ∧ ∑ i, x i = Q
    let cost := fun x : I → ℝ => ∑ i, r i * x i
    let uniform := fun u => ∃ x, ok x ∧ ∀ i, 0 < x i → r i ≤ u
    IsLeast {u | uniform u} m ∧ 0 ≤ cost X ∧ m * Q - cost X=∑ i, a i * max 0 (m - r i) ∧
      ∀ x, ok x → cost X ≤ cost x ∧ (cost X=cost x ↔
        ∀ i, (r i < m → x i=a i) ∧ (m < r i → x i=0)) := by
  classical
  intro X Q ok cost uniform
  have box i : X i ∈ Set.Icc 0 (a i) := by
    dsimp [X, order]; split_ifs
    · exact ⟨size i, le_rfl⟩
    · exact ⟨mul_nonneg part.1.le (size i),
        (mul_le_mul_of_nonneg_right part.2 (size i)).trans_eq (one_mul _)⟩
    · exact ⟨le_rfl, size i⟩
  have allow i (p : 0 < X i) : r i ≤ m := by
    by_contra! gt; simp [X, order, (not_lt_of_ge gt.le), gt.ne'] at p
  obtain ⟨j, tie, non⟩ := atM
  have positive : 0 < X j := by simpa [X, order, tie] using mul_pos part.1 non
  refine ⟨⟨⟨X,⟨box, rfl⟩, allow⟩, ?_⟩,
    sum_nonneg (fun i _ => mul_nonneg (rate i) (box i).1), ?_, ?_⟩
  · rintro u ⟨x, valid, accepted⟩; by_contra! low
    have stop i (h : u < r i) : x i=0 :=
      le_antisymm (le_of_not_gt (fun pos => h.not_ge (accepted i pos)))
      (valid.1 i).1
    have smaller i : x i ≤ X i := by
      by_cases cheap : r i < m
      · simpa [X, order, cheap] using (valid.1 i).2
      · rw [stop i (by linarith)]; exact (box i).1
    have strict : x j < X j := by rw [stop j (tie ▸ low)]; exact positive
    have bad := sum_lt_sum (fun i (_ : i ∈ univ) => smaller i) ⟨j, mem_univ _, strict⟩
    exact bad.ne valid.2
  · dsimp [Q, cost]; rw [mul_sum,← sum_sub_distrib]; apply sum_congr rfl; intro i _
    dsimp [X, order]; split_ifs with cheap tie
    · rw [max_eq_right (sub_nonneg.mpr cheap.le)]; ring
    · simp [tie]
    · simp [max_eq_left (by linarith : m - r i ≤ 0)]
  · intro x valid
    let E := fun i => (r i - m) * (x i - X i)
    have sign i : 0 ≤ E i := by
      rcases lt_trichotomy (r i) m with l|e|g
      · dsimp [E, X, order]; rw [ite_eq_left l]; exact mul_nonneg_of_nonpos_of_nonpos (by linarith)
          (sub_nonpos.mpr (valid.1 i).2)
      · simp [E, e]
      · simp [E, X, order, (not_lt_of_ge g.le), g.ne',
          mul_nonneg (sub_nonneg.mpr g.le) (valid.1 i).1]
    have eq : cost x - cost X=∑ i, E i := by
      have mass : (∑ i, m * x i)=(∑ i, m * X i) := by rw [← mul_sum,← mul_sum, valid.2]
      dsimp [E, cost]; simp_rw [sub_mul, mul_sub]; simp only [sum_sub_distrib]; linarith
    refine ⟨by linarith only [eq, sum_nonneg (fun i (_ : i ∈ univ) => sign i)], ?_⟩
    constructor
    · intro same i; have z := (sum_eq_zero_iff_of_nonneg (fun j (_ : j ∈ univ) => sign j)).1
          (show ∑ j, E j=0 by linarith only [eq, same]) i (mem_univ i)
      dsimp [E] at z; constructor <;> intro l
      · rw [show X i=a i by simp [X, order, l]] at z
        exact sub_eq_zero.mp ((mul_eq_zero.mp z).resolve_left (sub_ne_zero.mpr l.ne))
      · rw [show X i=0 by simp [X, order, (not_lt_of_ge l.le), l.ne'], sub_zero] at z
        exact (mul_eq_zero.mp z).resolve_left (sub_ne_zero.mpr l.ne')
    · intro all; have zero i : E i=0 := by
        rcases lt_trichotomy (r i) m with l|e|g
        · simp [E, X, order, l, (all i).1 l]
        · simp [E, e]
        · simp [E, X, order, (not_lt_of_ge g.le), g.ne', (all i).2 g]
      simp_rw [zero, sum_const_zero] at eq; linarith

end MathlibExt.GameTheory.InvoiceAcceleration
