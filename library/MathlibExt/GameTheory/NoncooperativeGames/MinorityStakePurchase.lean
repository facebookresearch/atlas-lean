/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Basic.Real.Basic
import Mathlib.Tactic

/-! # What a passive stake is worth to a quantity competitor -/

@[expose] public noncomputable section
namespace MathlibExt.GameTheory.MinorityStakePurchase

/-- **Operating cash flows after a passive share purchase.** Two producers select
quantities $x,y$ in the unit interval at zero cost. The unit clearing price is
$1-x-y$, including a negative price in oversupply. The first producer collects
fraction $s$ of the other's operating profit without acquiring quantity control.
The second decision maker keeps the remaining fraction. The purchase payment is
sunk when quantities are selected.

Source: Karlin and Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' 13 December 2016 edition, Definition 4.3.4, p. 83, compares a
player's payoff under deviations. The passive financial stake is specified here. -/
def cash (s x y : ℝ) : ℝ × ℝ := ((x + s * y) * (1 - x - y), (1 - s) * y * (1 - x - y))

/-- **The buyer of a passive stake can lose on small deals but gain on larger ones.**
For $0<s<1$, price the stake at $s/9$, its share of the other producer's standalone
earnings. The unique post-sale quantity equilibrium is $((1-s)/(3-s),1/(3-s))$.
Including the purchase price, the remaining owner gains strictly over $1/9$ for
every such deal. The buyer gains exactly when $5s-s²>3$, breaks even at equality,
and loses on the other side. Both regions occur strictly below full ownership.

Source: Karlin and Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' 13 December 2016 edition, Definition 4.3.4, p. 83, supplies the
unilateral equilibrium condition. The stake valuation reversal is proved here. -/
theorem purchase (s : ℝ) (stake : s ∈ Set.Ioo 0 1) :
    let X := (1 - s) / (3 - s); let Y := 1 / (3 - s)
    let I := Set.Icc (0 : ℝ) 1
    let stable := fun x y => x ∈ I ∧ y ∈ I ∧
      (∀ z ∈ I, (cash s z y).1≤(cash s x y).1) ∧ ∀ z ∈ I, (cash s x z).2≤(cash s x y).2
    let buyer := (cash s X Y).1 - s / 9; let seller := (cash s X Y).2 + s / 9
    (∀ x y, stable x y ↔ x=X ∧ y=Y) ∧ 1 / 9<seller ∧
      (1 / 9<buyer ↔ 3<5 * s - s ^ 2) ∧ (buyer=1 / 9 ↔ 5 * s - s ^ 2=3) ∧
        (buyer<1 / 9 ↔ 5 * s - s ^ 2<3) := by
  intro X Y I stable buyer seller; have sp := stake.1; have st := stake.2
  have den : 0<3 - s := by linarith
  have ex : X * (3 - s)=1 - s := div_mul_cancel₀ _ den.ne'
  have ey : Y * (3 - s)=1 := div_mul_cancel₀ _ den.ne'
  have ix : X ∈ I := ⟨div_nonneg (sub_nonneg.mpr st.le) den.le, (div_le_iff₀ den).2 (by linarith)⟩
  have iy : Y ∈ I := ⟨div_nonneg (by norm_num) den.le, (div_le_iff₀ den).2 (by linarith)⟩
  have rel : X=(1 - s) * Y := by dsimp [X, Y]; ring
  have aeq : 2 * X + (1 + s) * Y=1 := by nlinarith only [rel, ey]
  have beq : X + 2 * Y=1 := by nlinarith only [rel, ey]
  have A z y r (eq : 2 * r + (1 + s) * y=1) : (cash s r y).1 - (cash s z y).1=(z - r) ^ 2 := by
    dsimp [cash]; nlinarith only [congrArg (r*·) eq, congrArg (z*·) eq]
  have B z x r (eq : x + 2 * r=1) : (cash s x r).2 - (cash s x z).2=(1 - s) * (z - r) ^ 2 := by
    dsimp [cash]; have e : r * (1 - x - r) - z * (1 - x - z)=(z - r) ^ 2 := by
      nlinarith only [congrArg (r*·) eq, congrArg (z*·) eq]
    nlinarith only [congrArg ((1 - s)*·) e]
  have game x y : stable x y ↔ x=X ∧ y=Y := by
    constructor
    · rintro ⟨hx, _, one, two⟩; let b := (1 - x) / 2
      have ib : b ∈ I := ⟨by dsimp [b]; linarith [hx.2], by dsimp [b]; linarith [hx.1]⟩
      have bb : y=b := by
        by_contra ne; nlinarith only [two _ ib, B y x b (by dsimp [b]; ring),
          mul_pos (sub_pos.mpr st) (sq_pos_of_ne_zero (sub_ne_zero.mpr ne))]
      have yn : 0≤y := bb ▸ ib.1; have yu : y≤1 / 2 := by rw [bb]; dsimp [b]; linarith [hx.1]
      let a := (1 - (1 + s) * y) / 2
      have ia : a ∈ I := ⟨by dsimp [a]; nlinarith only [yu, mul_nonneg (sub_nonneg.mpr st.le) yn],
        by dsimp [a]; nlinarith only [yn, mul_nonneg sp.le yn]⟩
      have aa : x=a := by
        by_contra ne; nlinarith only [one _ ia, A x y a (by dsimp [a]; ring),
          sq_pos_of_ne_zero (sub_ne_zero.mpr ne)]
      dsimp [a] at aa; dsimp [b] at bb
      have yy : y=Y := by
        apply mul_right_cancel₀ den.ne'; nlinarith only [aa, bb, ey]
      exact ⟨by linarith only [yy, bb, beq], yy⟩
    · rintro ⟨rfl, rfl⟩; refine ⟨ix, iy, ?_, ?_⟩
      · intro z _; nlinarith only [A z Y X aeq, sq_nonneg (z - X)]
      · intro z _
        nlinarith only [B z X Y beq, mul_nonneg (sub_nonneg.mpr st.le) (sq_nonneg (z - Y))]
  let scale := 9 * (3 - s) ^ 2
  have pos : 0<scale := by dsimp [scale]; positivity
  have bg : (buyer - 1 / 9) * scale=s * (5 * s - s ^ 2 - 3) := by
    dsimp [buyer, cash, X, Y, scale]; field_simp; ring
  have sg : (seller - 1 / 9) * scale=(1 - s) * s * (6 - s) := by
    dsimp [seller, cash, X, Y, scale]; field_simp; ring
  have sign := mul_pos (mul_pos (sub_pos.mpr st) sp) (show 0<6 - s by linarith)
  refine ⟨game, ?_, ?_, ?_, ?_⟩
  · apply sub_pos.mp; apply pos_of_mul_pos_left (b := scale) _ pos.le; rwa [sg]
  · rw [← sub_pos,← mul_pos_iff_of_pos_right pos, bg, mul_pos_iff_of_pos_left sp, sub_pos]
  · rw [← sub_eq_zero,← mul_eq_zero_iff_right pos.ne', bg, mul_eq_zero_iff_left sp.ne', sub_eq_zero]
  · constructor
    · intro lt; have h := mul_neg_of_neg_of_pos (sub_neg.mpr lt) pos; rw [bg] at h
      exact sub_neg.mp (neg_of_mul_neg_right h sp.le)
    · intro lt; have h := mul_neg_of_pos_of_neg sp (sub_neg.mpr lt); rw [← bg] at h
      exact sub_neg.mp (neg_of_mul_neg_left h pos.le)

end MathlibExt.GameTheory.MinorityStakePurchase
