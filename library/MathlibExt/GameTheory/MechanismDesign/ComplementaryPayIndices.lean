/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Basic.Real.Basic
import Mathlib.Tactic

/-! # Complementary monitoring indices for performance pay -/

@[expose] public noncomputable section
namespace MathlibExt.GameTheory.ComplementaryPayIndices

/-- **Normalized contract surplus before index acquisition fees.** Effort responds to
output pay slope $e$. The effort benefit less resource cost is $2e-e^2$. Output also
contains a centered unit-variance shock $X$. The purchasable indices are $X+kZ$ and
$X-kZ$, for an independent centered unit-variance $Z$. Subtracting them from pay at
coefficients $u,v$ leaves the two risk charges displayed below. The agent's response
and the unit risk price at participation are inputs to the acquisition problem.

Source: Karlin and Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' 13 December 2016 edition, Definition 4.3.4, p. 83, compares feasible
payoffs. The complementary index menu and acquisition charges are specified here. -/
def surplus (k e u v : ℝ) := 2 * e - e ^ 2 - (e - u - v) ^ 2 - k ^ 2 * (u - v) ^ 2

/-- **One-at-a-time improvement can reject both indices although buying both is uniquely best.**
Fix a tolerance strictly between zero and one quarter. Choose one noise scale so that
even freely choosing all pay slopes
with either single index can improve gross surplus over no indices by less than that
tolerance. At any common fee above the tolerance but below a quarter, buying a single
index is strictly worse than the best unindexed policy. Yet buying both is the unique
optimal menu, has a unique contract and strictly beats buying neither. The same
signals work throughout this fee interval. The result is about complementary *purchases*,
not about identifying an optimal coefficient in a one-index regression.

Source: Karlin and Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' 13 December 2016 edition, Definition 4.3.4, p. 83, concerns unilateral
comparisons. The local purchase trap and joint optimum are derived here. -/
theorem purchases (z : ℝ) (target : z ∈ Set.Ioo 0 (1 / 4)) : ∃ k : ℝ, 1<k ∧
    let S := surplus k; let I := fun (buy : Bool) (x : ℝ) => if buy then x else 0
    (∀ e x, S e x 0<1 / 2 + z ∧ S e 0 x<1 / 2 + z) ∧ ∀ F ∈ Set.Ioo z (1 / 4 : ℝ),
      let R := fun (a b : Bool) e u v => S e (I a u) (I b v) - F * (a.toNat + b.toNat)
      R false false (1 / 2) 0 0=1 / 2 ∧ R true true 1 (1 / 2) (1 / 2)>1 / 2 ∧
      (∀ e u v, R true false e u v<1 / 2 ∧ R false true e u v<1 / 2) ∧
      ∀ a b e u v, R a b e u v≤R true true 1 (1 / 2) (1 / 2) ∧
        (R a b e u v=R true true 1 (1 / 2) (1 / 2) ↔
          a=true ∧ b=true ∧ e=1 ∧ u=1 / 2 ∧ v=1 / 2) := by
  let k := 1 / z; have kp : 0<k := one_div_pos.mpr target.1
  have big : 1<k := (one_lt_div target.1).2 (by linarith only [target.2])
  have kz : k * z=1 := one_div_mul_cancel target.1.ne'
  refine ⟨k, big, ?_⟩; intro S I
  have solo e x : S e x 0<1 / 2 + z := by
    have q : 1 / 2 - S e x 0 + x - k ^ 2 * x ^ 2=(2 * e - 1 - x) ^ 2 / 2 + x ^ 2 / 2 := by
      dsimp [S, surplus]; ring
    have px : x - k ^ 2 * x ^ 2≤z / 4 := by
      have sq := sq_nonneg (k * x - z / 2); have xx := congrArg (·*x) kz
      have zz := mul_nonneg target.1.le (sub_nonneg.mpr (show z≤1 by linarith only [target.2]))
      nlinarith only [sq, xx, zz]
    nlinarith only [q, px, target.1, sq_nonneg (2 * e - 1 - x), sq_nonneg x]
  have pair e x : S e x 0<1 / 2 + z ∧ S e 0 x<1 / 2 + z := by
    have same : S e 0 x=S e x 0 := by
      dsimp [S, surplus]; ring
    exact ⟨solo e x, same ▸ solo e x⟩
  refine ⟨pair, ?_⟩; intro F fee R
  have top : R true true 1 (1 / 2) (1 / 2)=1 - 2 * F := by norm_num [R, S, I, surplus]; ring
  have higher : 1 / 2<R true true 1 (1 / 2) (1 / 2) := by rw [top]; linarith only [fee.2]
  have isolated e u v : R true false e u v<1 / 2 ∧ R false true e u v<1 / 2 := by
    simp only [R, I, Bool.toNat_true, Bool.toNat_false, Nat.cast_one, Nat.cast_zero, ite_true,
      Bool.false_eq_true, ite_false, add_zero, zero_add, mul_one]
    constructor <;> linarith only [(pair e u).1, (pair e v).2, fee.1]
  refine ⟨by norm_num [R, S, I, surplus], higher, isolated, ?_⟩; intro a b e u v
  cases a <;> cases b
  · have gap : R false false e u v=1 / 2 - 2 * (e - 1 / 2) ^ 2 := by simp [R, S, I, surplus]; ring
    have lt : R false false e u v<R true true 1 (1 / 2) (1 / 2) := by
      nlinarith only [gap, higher, sq_nonneg (e - 1 / 2)]
    exact ⟨lt.le, iff_of_false lt.ne (by simp)⟩
  · have lt := (isolated e u v).2.trans higher; exact ⟨lt.le, iff_of_false lt.ne (by simp)⟩
  · have lt := (isolated e u v).1.trans higher; exact ⟨lt.le, iff_of_false lt.ne (by simp)⟩
  · have gap : R true true 1 (1 / 2) (1 / 2) - R true true e u v=
        (e - 1) ^ 2 + (e - u - v) ^ 2 + k ^ 2 * (u - v) ^ 2 := by
        rw [top]; simp [R, S, I, surplus]; ring
    have prod := mul_nonneg (sq_nonneg k) (sq_nonneg (u - v))
    refine ⟨by nlinarith only [gap, prod, sq_nonneg (e - 1), sq_nonneg (e - u - v)], ?_⟩
    simp only [true_and]; constructor
    · intro tie; have nezero (x : ℝ) (le : x ^ 2≤0) : x=0 := by nlinarith only [le, sq_nonneg x]
      have a := nezero (e - 1) (by linarith only [tie, gap, prod, sq_nonneg (e - u - v)])
      have b := nezero (e - u - v) (by linarith only [tie, gap, prod, sq_nonneg (e - 1)])
      have c : u=v := by
        by_contra ne
        nlinarith only [tie, gap, sq_nonneg (e - 1), sq_nonneg (e - u - v),
          mul_pos (sq_pos_of_pos kp) (sq_pos_of_ne_zero (sub_ne_zero.mpr ne))]
      exact ⟨by linarith only [a], by linarith only [a, b, c], by linarith only [a, b, c]⟩
    · rintro ⟨rfl, rfl, rfl⟩; rfl

end MathlibExt.GameTheory.ComplementaryPayIndices
