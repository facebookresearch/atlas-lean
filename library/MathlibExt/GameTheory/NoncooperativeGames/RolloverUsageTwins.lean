/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Basic.Real.Basic
import Mathlib.Tactic

/-! # Identifying two-date usage from coincident carryover observations -/

@[expose] public noncomputable section
namespace MathlibExt.GameTheory.RolloverUsageTwins

/-- **Feasible consumption of a unit allowance over two dates.** For a nonnegative conversion rate
$r$, the user can leave some current allowance unused. Each unused unit makes $r$ units available
tomorrow; the user is not obliged to redeem them. The balance has no value after the second date.

Source: Karlin and Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' 13 December 2016 edition, Definition 4.3.4, p. 83, concerns comparisons
of feasible choices. The conversion constraint and quadratic flow utilities are defined here. -/
def feasible (r x y : ℝ) := x ∈ Set.Icc 0 1 ∧ 0≤y ∧ y≤r * (1 - x)

/-- **Equal early use at two rates can mask strictly less use at every intervening rate.**
Prescribe two different positive conversion rates below one and common early usage
$c$ strictly between one half and one. Construct one pair of marginal-utility intercepts
for which these two rates are the only ones in the tested interval inducing early
usage $c$. At intermediate rates usage is strictly smaller. Future use is different
at the two endpoints. The theorem solves the user's joint choice, including the option
not to use the entire carried balance. No grant or preference changes between observations.

Source: Karlin and Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' 13 December 2016 edition, Definition 4.3.4, p. 83, compares choices by
payoffs. The inverse construction for coincident usage and its strict dip are proved here. -/
theorem identify (l h c : ℝ) (rates : 0 < l ∧ l < h ∧ h < 1) (use : c ∈ Set.Ioo (1 / 2) 1) :
    ∃ a b : ℝ, 0<a ∧ 0<b ∧ let U := fun x y : ℝ => a * x - x ^ 2 / 2 + b * y - y ^ 2 / 2
      let X := fun r : ℝ => c + (1 - c) * (r - l) * (r - h) / (1 + r ^ 2)
      let Y := fun r => r * (1 - X r)
      X l=c ∧ X h=c ∧ Y l<Y h ∧ ∀ r ∈ Set.Icc l h,
        (l<r ∧ r<h → X r<c) ∧ ∀ x y, (feasible r x y ∧
          ∀ u v, feasible r u v → U u v≤U x y) ↔ x=X r ∧ y=Y r := by
  let w := 1 - c; have wp : 0<w := sub_pos.mpr use.2
  let a := c + w * l * h; let b := w * (l + h)
  have hp := rates.1.trans rates.2.1
  refine ⟨a, b, by dsimp [a]; nlinarith only [use.1, mul_pos (mul_pos wp rates.1) hp],
    mul_pos wp (add_pos rates.1 hp), ?_⟩; intro U X Y
  have xl : X l=c := by simp [X]
  have xh : X h=c := by simp [X]
  refine ⟨xl, xh, by dsimp [Y]; rw [xl, xh]; exact mul_lt_mul_of_pos_right rates.2.1 wp, ?_⟩
  intro r rr; let D := 1 + r ^ 2; have dp : 0<D := by dsimp [D]; positivity
  have rn := rates.1.trans_le rr.1; have r1 := rr.2.trans_lt rates.2.2
  have id : X r * D=c * D + w * (r - l) * (r - h) := by
    dsimp [X, D, w]; rw [add_mul, div_mul_cancel₀ _ (by positivity)]
  have cap : X r≤c := by
    dsimp [X]; have v := mul_nonpos_of_nonneg_of_nonpos (mul_nonneg wp.le (sub_nonneg.mpr rr.1))
        (sub_nonpos.mpr rr.2); linarith only [div_nonpos_of_nonpos_of_nonneg v dp.le]
  have eq : X r * D=a - r * b + r ^ 2 := by dsimp [D, a, b, w] at id ⊢; linarith only [id]
  have nn : 0<X r := by
    have pos1 := mul_nonneg (sub_nonneg.mpr rr.1) (sub_nonneg.mpr rr.2)
    have less : (r - l) * (h - r)<1 := by
      nlinarith only [mul_pos (show 0<1 - (r - l) by linarith only [rates.1, r1])
        (show 0<1 - (h - r) by linarith only [rn, rates.2.2]),
        mul_le_mul_of_nonneg_right (show r - l≤1 by linarith only [rates.1, r1])
          (sub_nonneg.mpr rr.2),
        rates.2.2, rn]
    by_contra! no; have neg := mul_nonpos_of_nonpos_of_nonneg no dp.le
    have p := mul_lt_mul_of_pos_left less wp
    dsimp [D, w] at id neg p
    nlinarith only [id, neg, p, use.1,
      mul_nonneg (by linarith only [use.1] : 0≤c) (sq_nonneg r)]
  have yi : 0≤Y r := mul_nonneg rn.le (sub_nonneg.mpr (cap.trans use.2.le))
  have slack : 0<b - Y r := by
    have v : (b - Y r) * D=w * (l + h - r + r * l * h) := by
      dsimp [Y, D, a, b, w] at eq ⊢; linear_combination r * eq
    have pp := mul_pos wp (show 0<l + h - r + r * l * h by
      nlinarith only [rr.2, rates.1, mul_pos (mul_pos rn rates.1) hp])
    by_contra! no; nlinarith only [pp, v, mul_nonpos_of_nonpos_of_nonneg no dp.le]
  have foc : a - X r=r * (b - Y r) := by dsimp [Y, D] at eq ⊢; linarith only [eq]
  have box : feasible r (X r) (Y r) := ⟨⟨nn.le, cap.trans use.2.le⟩, yi, le_rfl⟩
  have diff x y : U (X r) (Y r) - U x y=((x - X r) ^ 2 + (y - Y r) ^ 2) / 2+
      (b - Y r) * (r * (1 - x) - y) := by
    dsimp only [U]; dsimp [Y] at foc ⊢; linear_combination (X r - x) * foc
  refine ⟨?_, ?_⟩
  · rintro ⟨s, t⟩; dsimp [X]
    have v := mul_neg_of_pos_of_neg (mul_pos wp (sub_pos.mpr s)) (sub_neg.mpr t)
    linarith only [div_neg_of_neg_of_pos v dp]
  · intro x y; constructor
    · rintro ⟨hx, win⟩; have v := win _ _ box; have g := mul_nonneg slack.le (sub_nonneg.mpr hx.2.2)
      constructor
      · by_contra ne
        nlinarith only [v, diff x y, g, sq_nonneg (y - Y r), sq_pos_of_ne_zero (sub_ne_zero.mpr ne)]
      · by_contra ne
        nlinarith only [v, diff x y, g, sq_nonneg (x - X r), sq_pos_of_ne_zero (sub_ne_zero.mpr ne)]
    · rintro ⟨rfl, rfl⟩; refine ⟨box, ?_⟩; intro u v ok
      nlinarith only [diff u v, sq_nonneg (u - X r), sq_nonneg (v - Y r),
        mul_nonneg slack.le (sub_nonneg.mpr ok.2.2)]

end MathlibExt.GameTheory.RolloverUsageTwins
