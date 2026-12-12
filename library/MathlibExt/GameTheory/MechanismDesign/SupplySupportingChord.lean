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

/-! # Supporting chords for randomized supply in multi-unit Vickrey auctions -/

@[expose] public noncomputable section
namespace MathlibExt.GameTheory.SupplySupportingChord

open Finset

/-- **Weighted receipt over a menu of supplies.** A finite menu indexes quantities $q_i$ of
identical units, and the value is $\sum_i p_iq_ib(q_i)$ for arbitrary real $b$ and $p$. It is the
expected receipt at a random supply when the weights $p_i$ are nonnegative and sum to one. The
receipts are Vickrey receipts when $b$ lists unit-demand bids in decreasing order, indexed from zero
and padded with zeros: supplying $k$ units then yields $k$ times the next highest bid $b(k)$. The
supply law assigns probabilities before allocation; bids are held fixed as supply varies. No
incentive or private-information assumption is needed here.

Source: Karlin and Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' 13 December 2016 edition, Definition 14.2.5, p. 237, gives the multi-unit Vickrey price.
The weighted receipt over a supply menu is defined here. -/
def receipt {I : Type*} [Fintype I] (q : I → ℕ) (b : ℕ → ℝ) (p : I → ℝ) :=
  ∑ i, p i * ((q i : ℝ) * b (q i))

private theorem mix {I : Type*} [Fintype I] (x y : I) (t : ℝ) (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    ∃ p : I → ℝ, (∀ i, 0 ≤ p i) ∧ ∀ f : I → ℝ, (∑ i, p i * f i) = t * f x + (1 - t) * f y := by
  classical
  refine ⟨fun i => (if i=x then t else 0) + (if i=y then 1 - t else 0), ?_, ?_⟩
  · intro i; dsimp only; split_ifs <;> linarith [ht.1, ht.2]
  · intro f; simp_rw [add_mul, ite_mul, zero_mul, sum_add_distrib]; simp

/-- **Exact optimality certificate for a two-supply lottery.** Fix a desired mean $u$ strictly
between two permitted quantities $q_x,q_y$. Let $L(v)=mv+c$ pass through the receipts at
both. Some feasible lottery attains $L(u)$. This is the largest expected receipt among all
lotteries of mean $u$ precisely when every menu receipt lies at or below $L$. If the line
dominates, a feasible law is optimal precisely when every positive-mass quantity lies on the
line. The characterization includes nonconcave receipt schedules and ties.

Source: Karlin and Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' 13 December 2016 edition, Definition 14.2.5, p. 237, specifies the uniform
price at each given supply. The fixed-mean lottery criterion is proved here. -/
theorem optimal {I : Type*} [Fintype I] (q : I → ℕ) (b : ℕ → ℝ) (x y : I) (u m c : ℝ)
    (lo : (q x : ℝ) < u) (hi : u < (q y : ℝ)) :
    let Q := fun i => (q i : ℝ); let R := fun i => Q i * b (q i); let L := fun z => m * z + c
    let law := fun p : I → ℝ => (∀ i, 0 ≤ p i) ∧ (∑ i, p i) = 1 ∧ (∑ i, p i * Q i) = u
    R x = L (Q x) → R y = L (Q y) →
    (∃ p, law p ∧ receipt q b p = L u) ∧
      ((∀ p, law p → receipt q b p ≤ L u) ↔ ∀ i, R i ≤ L (Q i)) ∧
      ((∀ i, R i ≤ L (Q i)) → ∀ p, law p →
        (receipt q b p = L u ↔ ∀ i, 0 < p i → R i = L (Q i))) := by
  intro Q R L law X Y
  have chord (i j : I) (a : Q i ≤ u) (d : u ≤ Q j) (lt : Q i < Q j) :
      let t := (Q j - u) / (Q j - Q i)
      ∃ p, law p ∧ (∀ f : I → ℝ, (∑ k, p k * f k) = t * f i + (1 - t) * f j) := by
    intro t; have den := sub_pos.mpr lt
    have id : t * (Q j - Q i) = Q j - u := div_mul_cancel₀ _ den.ne'
    obtain ⟨p, nn, w⟩ := mix i j t ⟨div_nonneg (sub_nonneg.mpr d) den.le,
      (div_le_one den).2 (by linarith)⟩
    refine ⟨p,⟨nn, ?_, ?_⟩, w⟩
    · simpa using w (fun _ => 1)
    · rw [w]; linarith
  have affine (p : I → ℝ) (ok : law p) : (∑ i, p i * L (Q i)) = L u := by
    dsimp [L]; simp_rw [mul_add,← mul_assoc]; rw [sum_add_distrib,← sum_mul, ok.2.1, one_mul]
    simp_rw [mul_comm (p _) m, mul_assoc,← mul_sum, ok.2.2]
  have gap (p : I → ℝ) (ok : law p) : L u - receipt q b p = ∑ i, p i * (L (Q i) - R i) := by
    rw [← affine p ok]; dsimp only [receipt]; rw [← sum_sub_distrib]; apply sum_congr rfl
    intro i _; dsimp [Q, R]; ring
  obtain ⟨p, ok, w⟩ := chord x y lo.le hi.le (lo.trans hi)
  refine ⟨⟨p, ok, ?_⟩,⟨?_, ?_⟩, ?_⟩
  · change (∑ i, p i * R i) = _; rw [← affine p ok, w, w, X, Y]
  · intro cap k; by_contra! bad
    rcases le_total (Q k) u with left|right
    · obtain ⟨v, valid, f⟩ := chord k y left hi.le (left.trans_lt hi)
      have e := cap v valid; change (∑ i, v i * R i) ≤ _ at e
      rw [← affine v valid, f, f, Y] at e
      nlinarith [mul_pos (div_pos (sub_pos.mpr hi) (sub_pos.mpr (left.trans_lt hi)))
        (sub_pos.mpr bad)]
    · obtain ⟨v, valid, f⟩ := chord x k lo.le right (lo.trans_le right)
      have e := cap v valid; change (∑ i, v i * R i) ≤ _ at e
      rw [← affine v valid, f, f, X] at e
      have lt : (Q k - u) / (Q k - Q x) < 1 :=
        (div_lt_one (sub_pos.mpr (lo.trans_le right))).2 (by linarith)
      nlinarith [mul_pos (sub_pos.mpr lt) (sub_pos.mpr bad)]
  · intro dom p ok; have h := gap p ok
    linarith [sum_nonneg (s := univ) fun i _ => mul_nonneg (ok.1 i) (sub_nonneg.mpr (dom i))]
  · intro dom p ok; rw [← sub_eq_zero,← neg_sub, neg_eq_zero, gap p ok]
    rw [sum_eq_zero_iff_of_nonneg (fun i _ => mul_nonneg (ok.1 i) (sub_nonneg.mpr (dom i)))]
    simp only [mem_univ, true_implies, mul_eq_zero, sub_eq_zero]; constructor
    · intro all i pos; exact ((all i).resolve_left pos.ne').symm
    · intro all i; rcases eq_or_lt_of_le (ok.1 i) with e|z
      · exact Or.inl e.symm
      · exact Or.inr (all i z).symm

end MathlibExt.GameTheory.SupplySupportingChord
