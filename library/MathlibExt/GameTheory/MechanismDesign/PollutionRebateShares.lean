/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Algebra.BigOperators.Field
public import Mathlib.Data.Fintype.Basic
import Mathlib.Tactic

/-! # Recycling a common pollution tax at an efficient interior emission profile -/

@[expose] public noncomputable section
namespace MathlibExt.GameTheory.PollutionRebateShares
open Finset

/-- **Private gain from changing one's emission level.** A firm's own benefit from
emissions $z≥0$ is $vz-bz^2/2$. It bears marginal damage $d$ per unit of total emissions.
Every unit is taxed at $t$, but the firm receives its fixed share $s$ of *all* receipts,
including its own tax. Holding all other emissions fixed, the change from $x$ to $y$
therefore accounts for an effective own tax $t(1-s)$ rather than $t$.

Source: Karlin and Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' 13 December 2016 edition, Example 4.3.2, p. 82, describes pollution costs.
The emission deviation gain with tax recycling is defined here. -/
def gain (v b d t s x y : ℝ) :=
  (v * y - b * y ^ 2 / 2) - (v * x - b * x ^ 2 / 2) - (d + t * (1 - s)) * (y - x)

private theorem stationary (b h x : ℝ) (slope : 0 < b) (pos : 0 < x) :
    (∀ y : ℝ, 0 ≤ y → h * (y - x) - b * (y - x) ^ 2 / 2 ≤ 0) ↔ h=0 := by
  constructor
  · intro ok; by_contra ne; rcases lt_or_gt_of_ne ne with neg|plus
    · let step := min (x / 2) (-h / b)
      have sp : 0 < step := lt_min (by linarith) (div_pos (by linarith) slope)
      have le : step ≤ x / 2 := min_le_left ..; have small : step ≤ -h / b := min_le_right ..
      have v := (le_div_iff₀ slope).1 small; have eq := ok (x - step) (by linarith)
      nlinarith only [eq, mul_nonneg (show 0 ≤ -h - step * b by linarith) sp.le,
        mul_pos (neg_pos.mpr neg) sp]
    · have e := ok (x + h / b) (by have z := div_pos plus slope; linarith)
      have z := div_mul_cancel₀ h slope.ne'; have u := div_pos plus slope
      nlinarith only [e, congrArg (·*(h / b)) z, mul_pos plus u]
  · rintro rfl y _; nlinarith only [mul_nonneg slope.le (sq_nonneg (y - x))]

/-- **Unique implementing tax and rebate shares.** For a finite set of at least two firms,
suppose total
marginal damage $D$ is positive and every firm's initial marginal benefit exceeds $D$.
Assume each quadratic coefficient $b_i$ is strictly positive and each individual damage
$d_i$ is nonnegative.
The unique efficient emission is $X_i=(v_i-D)/b_i$ for each firm. At this target,
nonnegative rebate shares summing to one deter all unilateral deviations exactly when the
common tax is $D$ and each share is $d_i/D$. The full marginal damage tax with unrelated
rebate weights need not implement the target. Zero individual damages are permitted.
Transfers do not enter social welfare, and a revenue-neutral scheme spends the actual tax
revenue at every profile, not just at the efficient profile.

Source: Karlin and Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' 13 December 2016 edition, Example 4.3.2, p. 82, treats a shared pollution
externality. The efficient targets and unique recycling rule are proved here. -/
theorem implement {I : Type*} [Fintype I] (many : 2 ≤ Fintype.card I) (v b d : I → ℝ)
    (slopes : ∀ i, 0 < b i) (damage : ∀ i, 0 ≤ d i) (pos : 0 < ∑ i, d i)
    (inter : ∀ i, (∑ j, d j) < v i) :
    let D := ∑ i, d i; let X := fun i => (v i - D) / b i
    let W := fun z : I → ℝ => (∑ i, (v i * z i - b i * (z i) ^ 2 / 2)) - D * (∑ i, z i)
    let stable := fun t (s : I → ℝ) => ∀ i y, 0 ≤ y → gain (v i) (b i) (d i) t (s i) (X i) y ≤ 0
    (∀ i, 0 < X i) ∧ (∀ z, W X - W z=∑ i, b i * (z i - X i) ^ 2 / 2) ∧
      (∀ t s, (∀ i, 0 ≤ s i) ∧ (∑ i, s i)=1 ∧ stable t s ↔ t=D ∧ ∀ i, s i=d i / D) ∧
      (∀ z : I → ℝ, (∑ i, (d i / D) * (D*∑ j, z j))=D*∑ j, z j) := by
  classical
  intro D X W stable
  have act i : 0 < X i := div_pos (sub_pos.mpr (inter i)) (slopes i)
  have eq i : X i * b i=v i - D := div_mul_cancel₀ _ (slopes i).ne'
  have foc t s : stable t s ↔ ∀ i, d i + t * (1 - s i)=D := by
    constructor
    · intro ok i; have z := (stationary (b i) (D - d i - t * (1 - s i)) (X i) (slopes i) (act i)).1
      have h : D - d i - t * (1 - s i)=0 := z (by
        intro y ny; have dev := ok i y ny; dsimp [gain] at dev
        linarith only [dev, congrArg (·*(y - X i)) (eq i)])
      linarith
    · intro h i y _; dsimp [gain]; rw [h i]
      nlinarith only [congrArg (·*(y - X i)) (eq i), mul_nonneg (slopes i).le (sq_nonneg (y - X i))]
  refine ⟨act, ?_, ?_, ?_⟩
  · intro z; dsimp [W]; rw [mul_sum, mul_sum,← sum_sub_distrib,← sum_sub_distrib,← sum_sub_distrib]
    apply sum_congr rfl; intro i _; linear_combination -(X i - z i) * (eq i)
  · intro t s; constructor
    · rintro ⟨_, reb, ok⟩; have z := sum_congr (s₁ := univ) rfl (fun i _ => (foc t s).1 ok i)
      rw [sum_add_distrib,← mul_sum, sum_sub_distrib, reb, sum_const, sum_const] at z
      simp only [card_univ, nsmul_eq_mul, mul_one] at z; change D + _= _ at z
      have n : (1 : ℝ) < Fintype.card I := by exact_mod_cast (show 1 < Fintype.card I by omega)
      have prod : (t - D) * ((Fintype.card I : ℝ) - 1)=0 := by linarith only [z]
      have tax := sub_eq_zero.mp ((mul_eq_zero.mp prod).resolve_right (sub_pos.mpr n).ne')
      refine ⟨tax, ?_⟩; intro i; apply (eq_div_iff pos.ne').2
      have e := (foc t s).1 ok i; rw [tax] at e; linarith only [e]
    · rintro ⟨rfl, share⟩
      refine ⟨fun i => by rw [share]; exact div_nonneg (damage i) pos.le, ?_, ?_⟩
      · simp_rw [share]; rw [← sum_div]; exact div_self pos.ne'
      · apply (foc _ _).2; intro i; rw [share]; field_simp [show D ≠ 0 from pos.ne']; ring
  · intro z; rw [← sum_mul,← sum_div]; change D / D * _= _; rw [div_self pos.ne', one_mul]

end MathlibExt.GameTheory.PollutionRebateShares
