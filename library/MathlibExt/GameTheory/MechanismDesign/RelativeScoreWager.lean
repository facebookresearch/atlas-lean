/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Basic.Real.Basic
import Mathlib.Tactic

/-! # Reporting against a competing forecast when net score payments balance -/

@[expose] public noncomputable section
namespace MathlibExt.GameTheory.RelativeScoreWager

/-- **Risk-adjusted return on a relative quadratic score.** The forecaster reports $x$
against a rival report $y$ on a binary outcome. The payment is the rival's squared error
less one's own. At belief $p$, the expected payment is $(x-y)(2p-x-y)$. Its variance is
$4p(1-p)(x-y)^2$. The effective nonnegative penalty $h$ includes this variance factor
and the forecaster's price of risk. Actual cash transfers sum to zero state by state,
though the two players evaluate them under their own beliefs.

Source: Karlin and Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' 13 December 2016 edition, Corollary 16.3.7, p. 295, gives a quadratic
scoring rule. The relative transfer and effective risk charge are defined here. -/
def utility (p h x y : ℝ) := (x - y) * (2 * p - x - y) - h * (x - y) ^ 2

/-- **Equilibrium report disagreement determines both subjective gains.** Take interior
binary beliefs $p,q$ and positive effective variance penalties $h,k$. With $D=1+h+k$,
let $d=(p-q)/D$. The unique pair of mutual best reports in $[0,1]$ is $X=p-hd$ and
$Y=q+kd$. Their difference is $d$. Beliefs can therefore be recovered from the reports
at the known penalties. The players' respective risk-adjusted returns are $(1+h)d^2$
and $(1+k)d^2$, so both strictly prefer participating to zero when their beliefs differ.
These returns are not two simultaneous cash profits measured under a common law.

Source: Karlin and Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' 13 December 2016 edition, Corollary 16.3.7, p. 295, concerns scoring
a forecast. The interacting reports and subjective participation gains are derived here. -/
theorem reports (p q h k : ℝ) (pI : p ∈ Set.Ioo 0 1) (qI : q ∈ Set.Ioo 0 1)
    (hp : 0 < h) (kp : 0 < k) :
    let D := 1 + h + k; let d := (p - q) / D; let X := p - h * d; let Y := q + k * d
    let I := Set.Icc (0 : ℝ) 1
    let best := fun u a x y => x ∈ I ∧ ∀ z ∈ I, utility u a z y ≤ utility u a x y
    (∀ x y, best p h x y ∧ best q k y x ↔ x=X ∧ y=Y) ∧ X - Y=d ∧
      p=X + h * (X - Y) ∧ q=Y + k * (Y - X) ∧ utility p h X Y=(1 + h) * d ^ 2 ∧
      utility q k Y X=(1 + k) * d ^ 2 ∧ (p ≠ q → 0 < utility p h X Y ∧ 0 < utility q k Y X) := by
  intro D d X Y I best
  have den : 0 < D := by dsimp [D]; positivity
  have raw : d * D=p - q := div_mul_cancel₀ _ den.ne'
  have diff : X - Y=d := by dsimp [D, X, Y] at raw ⊢; linarith only [raw]
  have mixX : X * D=(1 + k) * p + h * q := by dsimp [X, D] at raw ⊢; linear_combination -h * raw
  have mixY : Y * D=k * p + (1 + h) * q := by dsimp [Y, D] at raw ⊢; linear_combination k * raw
  have boxX : X ∈ I := by
    constructor
    · apply nonneg_of_mul_nonneg_left (b := D) _ den
      linarith only [mixX, mul_nonneg (by linarith : 0 ≤ 1 + k) pI.1.le, mul_nonneg hp.le qI.1.le]
    · apply le_of_mul_le_mul_right (a := D) _ den; dsimp [D] at mixX ⊢
      nlinarith only [mixX, mul_pos (by linarith : 0 < 1 + k) (sub_pos.mpr pI.2),
        mul_pos hp (sub_pos.mpr qI.2)]
  have boxY : Y ∈ I := by
    constructor
    · apply nonneg_of_mul_nonneg_left (b := D) _ den
      linarith only [mixY, mul_nonneg kp.le pI.1.le, mul_nonneg (by linarith : 0 ≤ 1 + h) qI.1.le]
    · apply le_of_mul_le_mul_right (a := D) _ den; dsimp [D] at mixY ⊢
      nlinarith only [mixY, mul_pos kp (sub_pos.mpr pI.2),
        mul_pos (by linarith : 0 < 1 + h) (sub_pos.mpr qI.2)]
  have br u a x y (uI : u ∈ Set.Ioo (0 : ℝ) 1) (ap : 0 < a) (yI : y ∈ I) :
      best u a x y ↔ (1 + a) * x=u + a * y := by
    let z := (u + a * y) / (1 + a); have pos : 0 < 1 + a := by linarith
    have eq : z * (1 + a)=u + a * y := div_mul_cancel₀ _ pos.ne'
    have inZ : z ∈ I := ⟨div_nonneg (add_nonneg uI.1.le (mul_nonneg ap.le yI.1)) pos.le,
      (div_le_one pos).2 (by nlinarith only [uI.2, mul_le_mul_of_nonneg_left yI.2 ap.le])⟩
    have gap t : utility u a z y - utility u a t y=(1 + a) * (t - z) ^ 2 := by
      dsimp [utility]; linear_combination 2 * (t - z) * eq
    constructor
    · intro ok; have bound := ok.2 z inZ
      by_contra ne; have neq : x ≠ z := by intro same; rw [same] at ne; apply ne; linarith only [eq]
      linarith only [gap x, bound, mul_pos pos (sq_pos_of_ne_zero (sub_ne_zero.mpr neq))]
    · intro h; have same : x=z := mul_right_cancel₀ pos.ne' (by linarith only [eq, h])
      subst x; refine ⟨inZ, ?_⟩; intro t _
      linarith only [gap t, mul_nonneg pos.le (sq_nonneg (t - z))]
  have ex : (1 + h) * X=p + h * Y := by
    dsimp [X, Y, D] at raw ⊢; linear_combination -h * raw
  have ey : (1 + k) * Y=q + k * X := by
    dsimp [X, Y, D] at raw ⊢; linear_combination k * raw
  have ux : utility p h X Y=(1 + h) * d ^ 2 := by
    dsimp [utility]; rw [diff]
    dsimp [X, Y, D] at raw ⊢; linear_combination -d * raw
  have uy : utility q k Y X=(1 + k) * d ^ 2 := by
    dsimp [utility]; rw [show Y - X= -d by linarith only [diff]]
    dsimp [X, Y, D] at raw ⊢; linear_combination -d * raw
  refine ⟨?_, diff, by linarith only [ex], ?_, ux, uy, ?_⟩
  · intro x y; constructor
    · rintro ⟨u, v⟩; have e := (br p h x y pI hp v.1).1 u; have f := (br q k y x qI kp u.1).1 v
      have xx : x=X := by
        apply mul_right_cancel₀ den.ne'; dsimp [D]
        linear_combination (1 + k) * (e - ex) + h * (f - ey)
      refine ⟨xx, ?_⟩; apply mul_right_cancel₀ (by linarith : (1 + k : ℝ) ≠ 0)
      rw [xx] at f; linarith only [f, ey]
    · rintro ⟨rfl, rfl⟩; exact ⟨(br _ _ _ _ pI hp boxY).2 ex, (br _ _ _ _ qI kp boxX).2 ey⟩
  · linarith only [ey]
  · intro ne; have nz : d ≠ 0 := div_ne_zero (sub_ne_zero.mpr ne) den.ne'
    rw [ux, uy]; constructor <;> positivity

end MathlibExt.GameTheory.RelativeScoreWager
