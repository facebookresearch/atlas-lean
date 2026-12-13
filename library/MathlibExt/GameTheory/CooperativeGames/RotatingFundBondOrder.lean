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

/-! # An expansion of a savings rotation can reverse its globally optimal order -/

@[expose] public section
namespace MathlibExt.GameTheory.RotatingFundBondOrder
open Finset

/-- **Terminal charge for a member's post-payout contributions.** A member contributes
$c$ per date, has growth factor $a$ per date, and has $r$ contributions left after
receiving the pot. Use as input the terminal value of those outstanding contributions:
the last is due at refund, the preceding one grows for one period, and so on. This is
the collateral charged for that position. The earliest payout has the most dates left.

Source: Karlin and Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' 13 December 2016 edition, Definition 6.4.1, p. 130, concerns repeated
interaction. The terminal charge and scheduling problem are specified here. -/
def due (c a : ℝ) : ℕ → ℝ
  | 0 => 0
  | r + 1 => due c a r + c * a ^ r

/-- **Adding identical members reverses the uniquely cheapest priority at any chosen size.**
Given any cutoff $m$, take $d=(3/2)2^m$ and $c=2d+2$, and fix two distinguished members
with contributions one and $d$ and growth factors four and two. All additional members have
the same contribution $c$ and growth factor four. In a rotation with $n$ additional members,
*every* pair of distinct
payout slots is available to the distinguished two. In the minimum-total-charge order
they must receive the first two payouts. The unit contributor comes first for $n≤m$;
the other comes first for $n>m$. Their positions are uniquely pinned even though the
identical members may permute. The bill starts with the all-identical schedule and
replaces exactly the charges at the two distinguished slots.

Source: Karlin and Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' 13 December 2016 edition, Definition 6.4.1, p. 130, describes repeated
play. The global ordering reversal under expansion is constructed here. -/
theorem priorities (m : ℕ) : ∃ d c : ℝ, 1<d ∧ d<c ∧
    let bill := fun n p q : ℕ => (∑ j ∈ range (n + 2), due c 4 j)+
      (due 1 4 p - due c 4 p) + (due d 2 q - due c 4 q)
    let legal := fun n p q : ℕ => p≤n + 1 ∧ q≤n + 1 ∧ p≠q
    ∀ n p q, (legal n p q ∧ ∀ i j, legal n i j → bill n p q≤bill n i j) ↔
      (n≤m ∧ p=n + 1 ∧ q=n) ∨ (m<n ∧ p=n ∧ q=n + 1) := by
  let d := (3 / 2 : ℝ) * 2 ^ m; let c := 2 * d + 2
  have ge : (1 : ℝ)≤2 ^ m := one_le_pow₀ (by norm_num) (n := m)
  have big : 1<d := by dsimp [d]; linarith only [ge]
  have gap : d<c := by dsimp [c]; linarith only [big]
  refine ⟨d, c, big, gap, ?_⟩; intro bill legal
  let U := fun p => due 1 4 p - due c 4 p; let V := fun q => due d 2 q - due c 4 q
  have powers n : (4 : ℝ) ^ n=(2 : ℝ) ^ n * 2 ^ n := by rw [← mul_pow]; norm_num
  have Uanti : StrictAnti U := by
    apply strictAnti_nat_of_succ_lt; intro i; dsimp [U, due]
    nlinarith only [mul_pos (show 0<c - 1 by linarith only [big, gap])
      (pow_pos (by norm_num : (0 : ℝ)<4) i)]
  have Vanti : StrictAnti V := by
    apply strictAnti_nat_of_succ_lt; intro i; dsimp [V, due]
    have h : (2 : ℝ) ^ i≤4 ^ i := pow_le_pow_left₀ (by norm_num) (by norm_num) i
    linarith only [mul_le_mul_of_nonneg_left h (show 0≤d by linarith),
      mul_lt_mul_of_pos_right gap (pow_pos (by norm_num : (0 : ℝ)<4) i)]
  have order (n p q i j : ℕ) (pi : p ≤ i) (qj : q ≤ j) :
      bill n i j≤bill n p q ∧ (bill n i j=bill n p q → i=p ∧ j=q) := by
    dsimp only [bill]; change _ + U i + V j≤_ + U p + V q ∧ (_ + U i + V j=_ + U p + V q → _)
    have A := Uanti.antitone pi; have B := Vanti.antitone qj
    refine ⟨by linarith only [A, B], ?_⟩; intro e; constructor
    · by_contra ne; linarith only [Uanti (lt_of_le_of_ne pi (Ne.symm ne)), B, e]
    · by_contra ne; linarith only [Vanti (lt_of_le_of_ne qj (Ne.symm ne)), A, e]
  have delta n : bill n (n + 1) n - bill n n (n + 1)=(4 : ℝ) ^ n - d * 2 ^ n := by
    dsimp [bill, due]; ring
  have swap n : (n≤m → bill n (n + 1) n<bill n n (n + 1)) ∧
      (m<n → bill n n (n + 1)<bill n (n + 1) n) := by
    have e := delta n; rw [powers] at e
    have pn := pow_pos (by norm_num : (0 : ℝ)<2) n; have pm := pow_pos (by norm_num : (0 : ℝ)<2) m
    constructor
    · intro l; have h : (2 : ℝ) ^ n≤2 ^ m := pow_le_pow_right₀ (by norm_num) l
      have lt : (2 : ℝ) ^ n<d := by dsimp [d]; linarith only [h, pm]
      linarith only [e, mul_lt_mul_of_pos_right lt pn]
    · intro l; have h : (2 : ℝ) ^ (m + 1)≤2 ^ n := pow_le_pow_right₀ (by norm_num) l
      rw [pow_succ] at h; have lt : d<(2 : ℝ) ^ n := by dsimp [d]; linarith only [h, pm]
      linarith only [e, mul_lt_mul_of_pos_right lt pn]
  intro n p q
  have ab : legal n (n + 1) n := by dsimp [legal]; omega
  have ba : legal n n (n + 1) := by dsimp [legal]; omega
  constructor
  · rintro ⟨valid, win⟩; obtain ⟨one, two, ne⟩ := valid
    rcases lt_or_gt_of_ne ne with l|l
    · have t := order n p q n (n + 1) (by omega) two
      obtain ⟨rfl, rfl⟩ := t.2 (le_antisymm t.1 (win _ _ ba))
      right; exact ⟨by by_contra! h; exact ((swap _).1 h).not_ge (win _ _ ab), rfl, rfl⟩
    · have t := order n p q (n + 1) n one (by omega)
      obtain ⟨rfl, rfl⟩ := t.2 (le_antisymm t.1 (win _ _ ab))
      left; exact ⟨by by_contra! h; exact ((swap _).2 h).not_ge (win _ _ ba), rfl, rfl⟩
  · rintro (⟨small, ep, eq⟩|⟨large, ep, eq⟩) <;> subst p <;> subst q
    · refine ⟨ab, ?_⟩; rintro i j ⟨one, two, ne⟩; rcases lt_or_gt_of_ne ne with l|l
      · exact ((swap _).1 small).le.trans (order _ i j n (n + 1) (by omega) two).1
      · exact (order _ i j (n + 1) n one (by omega)).1
    · refine ⟨ba, ?_⟩; rintro i j ⟨one, two, ne⟩; rcases lt_or_gt_of_ne ne with l|l
      · exact (order _ i j n (n + 1) (by omega) two).1
      · exact ((swap _).2 large).le.trans (order _ i j (n + 1) n one (by omega)).1

end MathlibExt.GameTheory.RotatingFundBondOrder
