/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Basic.Real.Basic
import Mathlib.Tactic

/-! # Clearing two estates that owe parts of their debts to each other -/

@[expose] public noncomputable section
namespace MathlibExt.GameTheory.ReciprocalEstateClearing

/-- **Proportional clearing for reciprocal claims.** The two estates owe total debts $A,B$
and hold outside assets $u,v$. Fractions $a$ of the second estate's payout and $b$ of the
first estate's payout are owed to the other estate; the rest goes to outside creditors.
Each estate distributes all its available assets up to its nominal debt. Thus incoming
payments and outgoing distributions have to be settled simultaneously.

Source: Karlin and Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' 13 December 2016 edition, Definition 11.2.1, p. 198, introduces a single
insolvent estate. The reciprocal-claims clearing equations are defined here. -/
def Clears (A B u v a b x y : ℝ) := x=min A (u + a * y) ∧ y=min B (v + b * x)

private theorem capped (C w r x : ℝ) (hr : r < 1) :
    x=min C (w + r * x) ↔ x=min C (w / (1 - r)) := by
  have pos : 0 < 1 - r := by linarith
  have lower t : t ≤ w / (1 - r) ↔ t ≤ w + r * t := by
    rw [le_div_iff₀ pos]; constructor <;> intro h <;> linarith
  constructor
  · intro eq; rcases le_total C (w + r * x) with h | h
    · rw [min_eq_left h] at eq; subst x; exact (min_eq_left ((lower C).2 h)).symm
    · rw [min_eq_right h] at eq; have e : x=w / (1 - r) := (eq_div_iff pos.ne').2 (by linarith)
      rw [← e, min_eq_right (by linarith)]
  · intro eq; rcases le_total C (w / (1 - r)) with h | h
    · rw [min_eq_left h] at eq; subst x; exact (min_eq_left ((lower C).1 h)).symm
    · rw [min_eq_right h] at eq; have e := (eq_div_iff pos.ne').1 eq
      rw [← eq] at h; rw [min_eq_right (by linarith : w + r * x ≤ C)]; linarith

/-- **Unique payments and the full-solvency region.** Assume nonnegative debts and outside
assets, fractions in $[0,1]$, and $ab<1$. The first payout is the least of its debt,
$u+aB$, and $(u+av)/(1-ab)$; the second has the symmetric formula. Both are paid in full
exactly when each estate's outside assets plus its share of the other's *nominal* debt
cover its own nominal debt. The formulas also cover one-sided obligations, zero nominal
debt and assets lying exactly on a default boundary.

Source: Karlin and Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' 13 December 2016 edition, Definition 11.2.1, p. 198, specifies bankruptcy
claims and assets. The joint clearing formula and joint solvency criterion are proved here. -/
theorem settle (A B u v a b : ℝ) (debt : 0 ≤ A ∧ 0 ≤ B) (cash : 0 ≤ u ∧ 0 ≤ v)
    (shares : a ∈ Set.Icc 0 1 ∧ b ∈ Set.Icc 0 1) (outside : a * b < 1) :
    let X := min (min A (u + a * B)) ((u + a * v) / (1 - a * b))
    let Y := min (min B (v + b * A)) ((v + b * u) / (1 - b * a))
    (∀ x y, Clears A B u v a b x y ↔ x=X ∧ y=Y) ∧ X ∈ Set.Icc 0 A ∧ Y ∈ Set.Icc 0 B ∧
      (X=A ∧ Y=B ↔ A ≤ u + a * B ∧ B ≤ v + b * A) := by
  intro X Y
  have reduce (P Q s t g h z : ℝ) (ng : 0 ≤ g) (lt : g * h < 1) :
      z=min P (s + g * min Q (t + h * z)) ↔
        z=min (min P (s + g * Q)) ((s + g * t) / (1 - g * h)) := by
    rw [mul_min_of_nonneg _ _ ng, add_min,← min_assoc]; apply Iff.trans _ (capped _ _ _ _ lt)
    have e : s + g * (t + h * z)=s + g * t + g * h * z := by ring
    rw [e]
  have symmetrical : b * a < 1 := by simpa [mul_comm] using outside
  have extract x y (ok : Clears A B u v a b x y) : x=X ∧ y=Y := by
    exact ⟨(reduce _ _ _ _ _ _ _ shares.1.1 outside).1 (ok.2 ▸ ok.1),
      (reduce _ _ _ _ _ _ _ shares.2.1 symmetrical).1 (ok.1 ▸ ok.2)⟩
  let y := min B (v + b * X)
  have ok : Clears A B u v a b X y := ⟨(reduce _ _ _ _ _ _ _ shares.1.1 outside).2 rfl, rfl⟩
  have e := (extract _ _ ok).2; rw [e] at ok
  have x0 : 0 ≤ X := by
    dsimp [X]; exact le_min (le_min debt.1 (add_nonneg cash.1 (mul_nonneg shares.1.1 debt.2)))
      (div_nonneg (add_nonneg cash.1 (mul_nonneg shares.1.1 cash.2)) (sub_nonneg.mpr outside.le))
  have y0 : 0 ≤ Y := by rw [← e]; exact le_min debt.2 (add_nonneg cash.2 (mul_nonneg shares.2.1 x0))
  refine ⟨fun x y => ⟨extract x y, by rintro ⟨rfl, rfl⟩; exact ok⟩,
    ⟨x0, ok.1.trans_le (min_le_left ..)⟩,⟨y0, ok.2.trans_le (min_le_left ..)⟩, ?_⟩
  constructor
  · rintro ⟨x, y⟩; rw [x, y] at ok
    exact ⟨ok.1.trans_le (min_le_right ..), ok.2.trans_le (min_le_right ..)⟩
  · rintro ⟨x, y⟩; have pair := extract A B ⟨(min_eq_left x).symm, (min_eq_left y).symm⟩
    exact ⟨pair.1.symm, pair.2.symm⟩

end MathlibExt.GameTheory.ReciprocalEstateClearing
