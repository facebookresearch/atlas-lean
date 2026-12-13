/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Basic.Real.Basic
import Mathlib.Tactic

/-! # Who gains most from coordinating two advertising budgets? -/

@[expose] public noncomputable section
namespace MathlibExt.GameTheory.CoalitionAdvertisingSpillIn

/-- **Profit increment from advertising in a three-firm market.** Effort $x≥0$ wins
one unit of custom per unit spent on promotion, drawing half from each rival.
A firm with margin $m$ facing efforts $y,z$ receives the net demand change at its
own margin and incurs quadratic effort cost. Base sales do not affect any choices.

Source: Karlin and Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' 13 December 2016 edition, Definition 4.3.4, p. 83, compares unilateral
choices. The advertising technology is specific to this market. -/
def profit (m x y z : ℝ) := m * (x - (y + z) / 2) - x ^ 2 / 2

/-- **An advertising alliance can help its outside rival more than the partners combined.**
Let the two partners have margins $p≥q>0$ and the outsider margin $p/2$. Start from
separate profit maximization and then allow the partners to coordinate both efforts
for joint profit. Holding the outsider at its optimal effort, the unique coordinated
efforts are $p-q/2$ and $\max(0,q-p/2)$. The nonmember gains strictly more profit than
the sum gained by the partners exactly when $p/3<q<p$. At $q=p/3$ and $q=p$ the
gains coincide. The lower-margin member need not be an active advertiser for the
outside firm to gain more than the alliance.

Source: Karlin and Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' 13 December 2016 edition, Definition 4.3.4, p. 83, supplies the unilateral
comparison. The coalition and the comparison of beneficiaries are derived here. -/
theorem beneficiaries (p q : ℝ) (pos : 0 < q) (hq : q ≤ p) :
    let c := p / 2; let X := p - q / 2; let Y := max 0 (q - p / 2)
    let pair := fun x y => profit p x y c + profit q y x c
    let G := pair X Y - pair p q; let H := profit c c X Y - profit c c p q
    (∀ m y z : ℝ, 0≤m → ∀ x, 0≤x → profit m x y z≤profit m m y z ∧
      (profit m x y z=profit m m y z ↔ x=m)) ∧
      0≤X ∧ 0≤Y ∧ (∀ x y, 0≤x → 0≤y → pair x y≤pair X Y ∧
        (pair x y=pair X Y ↔ x=X ∧ y=Y)) ∧
      (G<H ↔ p / 3<q ∧ q<p) ∧ (G=H ↔ q=p / 3 ∨ q=p) := by
  intro c X Y pair G H; have pp := pos.trans_le hq
  have hold y (yn : 0≤y) : 0≤(y - Y) * (Y - (q - p / 2)) := by
    dsimp [Y]; rcases le_total 0 (q - p / 2) with l|r
    · rw [max_eq_right l]; simp
    · rw [max_eq_left r]; exact mul_nonneg (by linarith) (by linarith)
  have gap x y : pair X Y - pair x y=((x - X) ^ 2 + (y - Y) ^ 2) / 2
      +(y - Y) * (Y - (q - p / 2)) := by
    dsimp [pair, profit, X]; ring
  refine ⟨?_, by dsimp [X]; linarith, le_max_left .., ?_, ?_⟩
  · intro m y z _ x _
    have e : profit m m y z - profit m x y z=(x - m) ^ 2 / 2 := by dsimp [profit]; ring
    refine ⟨by nlinarith only [e, sq_nonneg (x - m)], ?_, ?_⟩
    · intro eq; by_contra ne; nlinarith only [eq, e, sq_pos_of_ne_zero (sub_ne_zero.mpr ne)]
    · rintro rfl; rfl
  · intro x y _ yn; have offset := hold y yn
    refine ⟨by nlinarith only [gap x y, offset,
      sq_nonneg (x - X), sq_nonneg (y - Y)], ?_, ?_⟩
    · intro eq; constructor
      · by_contra ne; nlinarith only [eq, gap x y, offset, sq_nonneg (y - Y),
          sq_pos_of_ne_zero (sub_ne_zero.mpr ne)]
      · by_contra ne; nlinarith only [eq, gap x y, offset, sq_nonneg (x - X),
          sq_pos_of_ne_zero (sub_ne_zero.mpr ne)]
    · rintro ⟨rfl, rfl⟩; rfl
  · rcases le_total (q - p / 2) 0 with l|r
    · have e : 8 * (H - G)=q * (3 * q - p) := by
        dsimp [H, G, pair, profit, X, Y, c]; rw [max_eq_left l]; ring
      have strict : q<p := by linarith
      constructor
      · constructor
        · intro hz; refine ⟨?_, strict⟩; by_contra! no
          nlinarith only [hz, e, mul_nonpos_of_nonneg_of_nonpos pos.le
            (show 3 * q - p≤0 by linarith)]
        · rintro ⟨z, _⟩; nlinarith only [e, mul_pos pos (show 0<3 * q - p by linarith)]
      · constructor
        · intro z; have fac : q * (3 * q - p)=0 := by linarith only [e, z]
          exact Or.inl (by linarith only [(mul_eq_zero.mp fac).resolve_left pos.ne'])
        · rintro (z|z) <;> nlinarith only [e, congrArg (q*·) z, strict, z]
    · have e : 8 * (H - G)=q * (p - q) := by
        dsimp [H, G, pair, profit, X, Y, c]; rw [max_eq_right r]; ring
      have low : p / 3<q := by linarith
      constructor
      · constructor
        · intro z; refine ⟨low, lt_of_le_of_ne hq ?_⟩; intro same; rw [same] at e; linarith
        · rintro ⟨_, z⟩; nlinarith only [e, mul_pos pos (sub_pos.mpr z)]
      · constructor
        · intro z; have fac : q * (p - q)=0 := by linarith only [e, z]
          exact Or.inr (by linarith only [(mul_eq_zero.mp fac).resolve_left pos.ne'])
        · rintro (z|z) <;> nlinarith only [e, congrArg (q*·) z, low, z]

end MathlibExt.GameTheory.CoalitionAdvertisingSpillIn
