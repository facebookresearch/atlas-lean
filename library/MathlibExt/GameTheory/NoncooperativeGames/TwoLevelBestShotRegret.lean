/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Basic.Real.Basic
import Mathlib.Tactic

/-! # A shared service supplied at the better of two efforts -/

@[expose] public noncomputable section
namespace MathlibExt.GameTheory.TwoLevelBestShotRegret

/-- **Return to a fixed effort against an independent two-level service lottery.**
Both providers enjoy the larger of the two realized efforts. A provider choosing
$z$ pays $z^2/2$. The rival chooses $a$ with probability $p$ and $b$ otherwise.
Efforts lie in the unit interval. The net return includes the shared benefit even
when the chosen provider does none of the work.

Source: Karlin and Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' 13 December 2016 edition, Definition 4.3.5, p. 83, compares mixed
returns. This service rule and effort cost are specified here. -/
def payoff (p a b z : ℝ) := p * max z a + (1 - p) * max z b - z ^ 2 / 2

/-- **The unique best two-level service lottery leaves a deviation worth one thirty-second.**
Require the providers to draw independently from the same two distinct effort levels
$0≤a<b≤1$, with lower-level probability $0<p<1$. Compare following that lottery
with unilaterally choosing any pure effort in $[0,1]$. Every such lottery admits a
gain of at least $1/32$: any upper bound on all gains must be that large. The only
lottery keeping every gain at most $1/32$ chooses $1/4$ and $3/4$ equally often.
This concerns symmetric independent lotteries on two levels, not a restriction
of the deviating provider to the two efforts on the menu.

Source: Karlin and Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' 13 December 2016 edition, Definition 4.3.5, p. 83, gives the deviation
criterion. The optimal two-level approximation is derived here. -/
theorem leastRegret (p a b : ℝ) (prob : p ∈ Set.Ioo 0 1) (levels : 0 ≤ a ∧ a < b ∧ b ≤ 1) :
    let E := p * payoff p a b a + (1 - p) * payoff p a b b
    let safe := fun e : ℝ => ∀ z ∈ Set.Icc (0 : ℝ) 1, payoff p a b z - E≤e
    (∀ e, safe e → 1 / 32≤e) ∧ (safe (1 / 32) ↔ p=1 / 2 ∧ a=1 / 4 ∧ b=3 / 4) := by
  intro E safe; have pp := prob.1; have qp := sub_pos.mpr prob.2
  obtain ⟨an, ab, bb⟩ := levels; have bn := an.trans ab.le; have aa := ab.le.trans bb
  have ua : payoff p a b a=p * a + (1 - p) * b - a ^ 2 / 2 := by simp [payoff, max_eq_right ab.le]
  have ub : payoff p a b b=b - b ^ 2 / 2 := by rw [payoff, max_self, max_eq_left ab.le]; ring
  have avg : E=p * (p * a + (1 - p) * b - a ^ 2 / 2) + (1 - p) * (b - b ^ 2 / 2) := by
    dsimp only [E]; rw [ua, ub]
  have cert e (yes : safe e) :
      3 * (p - 1 / 2) ^ 2 / 8+
        p * (a - p / 2) ^ 2 / 2 + (1 - p) * (b - (1 + p) / 2) ^ 2 / 2≤e - 1 / 32 := by
    have h0 := yes 0 ⟨le_rfl, zero_le_one⟩; have h1 := yes 1 ⟨zero_le_one, le_rfl⟩
    have hp := yes p ⟨pp.le, prob.2.le⟩
    simp only [payoff, max_eq_right an, max_eq_right bn] at h0
    simp only [payoff, max_eq_left aa, max_eq_left bb] at h1
    dsimp [payoff] at hp
    have mp := mul_le_mul_of_nonneg_left (le_max_left p a) pp.le
    have mb := mul_le_mul_of_nonneg_left (le_max_right p b) qp.le
    have z : p ^ 2 / 2 + (1 - p) * b≤E + e := by
      nlinarith only [hp, mp, mb]
    have l : p * a + (1 - p) * b - a ^ 2 / 2 + p ^ 2 / 8 + (a - p / 2) ^ 2 / 2≤E + e := by
      nlinarith only [h0, z]
    have r : b - b ^ 2 / 2 + (1 - p) ^ 2 / 8 + (b - (1 + p) / 2) ^ 2 / 2≤E + e := by
      nlinarith only [h1, z]
    have h := add_le_add (mul_le_mul_of_nonneg_left l pp.le) (mul_le_mul_of_nonneg_left r qp.le)
    nlinarith only [h, avg]
  have general e (yes : safe e) : (1 : ℝ) / 32≤e := by
    nlinarith only [cert e yes, sq_nonneg (p - 1 / 2), mul_nonneg pp.le (sq_nonneg (a - p / 2)),
      mul_nonneg qp.le (sq_nonneg (b - (1 + p) / 2))]
  refine ⟨general, ?_, ?_⟩
  · intro h; have k := cert _ h
    have l := mul_nonneg pp.le (sq_nonneg (a - p / 2))
    have r := mul_nonneg qp.le (sq_nonneg (b - (1 + p) / 2))
    have pr : p=1 / 2 := by nlinarith only [k, l, r, sq_nonneg (p - 1 / 2)]
    rw [pr] at k l r; exact ⟨pr, by nlinarith only [k, r, sq_nonneg (a - 1 / 4)],
      by nlinarith only [k, l, sq_nonneg (b - 3 / 4)]⟩
  · rintro ⟨rfl, rfl, rfl⟩ z _; dsimp [E, payoff]
    norm_num; simp only [max_def]; split_ifs <;>
      nlinarith only [sq_nonneg z, sq_nonneg (z - 1 / 2), sq_nonneg (z - 1)]

end MathlibExt.GameTheory.TwoLevelBestShotRegret
