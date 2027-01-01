/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Basic.Real.Basic
import Mathlib.Tactic

/-! # When coupon-induced sales cover discounts on existing sales -/

@[expose] public noncomputable section
namespace MathlibExt.GameTheory.CouponCrossRedemption

/-- **Extra retail profit from a common coupon.** Use one unit mass of existing customers
who would buy at the list price and $r$ units of new shoppers whose values fall short
of that price by $g>0$. In both groups redemption effort is uniform on $[0,1]$. A
discount $d$ up to the initial unit margin $M≤1$ is redeemed by fraction $d$ of existing
buyers, but only the positive part of $d-g$ of new shoppers buys. A redeemed new sale
earns margin $M-d$. Existing redemptions cost $d$ each and are not new sales. Zero
discount without a coupon is the baseline, and ties in effort have zero mass.

Source: Karlin and Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' 13 December 2016 edition, §15.6.1, p. 280, discusses posted-price
revenue. The two redemption thresholds and incremental retail bill are defined here. -/
def extra (M g r d : ℝ) := r * max 0 (d - g) * (M - d) - d ^ 2

/-- **The customer-mix threshold and break-even coupon.** Assume $0<g<M≤1$ and $r≥0$.
Some positive discount breaks even exactly when $r≥4gM/(M-g)^2$, and can strictly improve
profit exactly when the inequality is strict. At equality the only positive break-even
discount is $2gM/(g+M)$; both that coupon and no coupon are optimal. Below threshold
every positive coupon loses money. Above threshold the unique optimal discount is
$r(M+g)/(2(1+r))$, strictly between $g$ and $M$. The thresholds refer to the size ratio
of potential new shoppers to existing customers, not to the realized redemption ratio.

Source: Karlin and Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' 13 December 2016 edition, §15.6.1, p. 280, discusses pricing digital
goods. The customer-mix test, threshold coupon and maximizer are derived here. -/
theorem entry (M g r : ℝ) (gap : 0 < g) (viable : g < M) (unit : M ≤ 1) (mass : 0 ≤ r) :
    let R := 4 * g * M / (M - g) ^ 2; let d := 2 * g * M / (M + g)
    let h := r * (M + g) / (2 * (1 + r))
    let legal := Set.Ioc (0 : ℝ) M
    d ∈ Set.Ioo g M ∧ (∀ x ∈ legal, x ≤ 1 ∧ max 0 (x - g) ≤ 1) ∧
      ((∃ x ∈ legal, 0 ≤ extra M g r x) ↔ R ≤ r) ∧
      ((∃ x ∈ legal, 0 < extra M g r x) ↔ R < r) ∧
      (r=R → ∀ x ∈ Set.Icc 0 M, extra M g r x ≤ 0 ∧ (extra M g r x=0 ↔ x=0 ∨ x=d)) ∧
      (R < r → h ∈ Set.Ioo g M ∧ 0 < extra M g r h ∧
        ∀ x ∈ Set.Icc 0 M, extra M g r x ≤ extra M g r h ∧
          (extra M g r x=extra M g r h ↔ x=h)) := by
  intro R d h legal
  have mp := gap.trans viable; have sum := add_pos mp gap; have dg := sub_pos.mpr viable
  have Rpos : 0 < R := by dsimp [R]; positivity
  have dx : g < d := (lt_div_iff₀ sum).2 (by nlinarith only [mul_pos gap dg])
  have dm : d < M := (div_lt_iff₀ sum).2 (by nlinarith only [mul_pos mp dg])
  have dl : d ∈ legal := ⟨gap.trans dx, dm.le⟩
  have Rval : R * (M - g) ^ 2=4 * g * M := div_mul_cancel₀ _ (sq_pos_of_pos dg).ne'
  have dval : d * (M + g)=2 * g * M := div_mul_cancel₀ _ sum.ne'
  have tangent x (xg : g ≤ x) : extra M g R x= -(((M + g) * x - 2 * g * M) ^ 2 / (M - g) ^ 2) := by
    dsimp [extra, R]; rw [max_eq_right (sub_nonneg.mpr xg)]; field_simp [dg.ne']; ring
  have atD : extra M g R d=0 := by
    rw [tangent d dx.le]; rw [show (M + g) * d - 2 * g * M=0 by linarith only [dval]]; ring
  have diff s t x : extra M g s x - extra M g t x=(s - t) * max 0 (x - g) * (M - x) := by
    dsimp [extra]; ring
  have test x (hx : x ∈ legal) (ok : 0 ≤ extra M g r x) : g < x ∧ x < M ∧ R ≤ r := by
    have a : g < x := by
      by_contra! no; dsimp [extra] at ok; rw [max_eq_left (sub_nonpos.mpr no)] at ok
      nlinarith only [ok, sq_pos_of_pos hx.1]
    have b : x < M := lt_of_le_of_ne hx.2 (by
      rintro rfl; dsimp [extra] at ok; nlinarith only [ok, sq_pos_of_pos hx.1])
    refine ⟨a, b, ?_⟩; by_contra! low; have move := diff r R x
    rw [max_eq_right (sub_nonneg.mpr a.le)] at move
    have loss : extra M g R x ≤ 0 := by rw [tangent x a.le]; exact neg_nonpos.mpr (by positivity)
    have dec := mul_neg_of_neg_of_pos (sub_neg.mpr low) (sub_pos.mpr a)
    linarith only [move, ok, loss, mul_neg_of_neg_of_pos dec (sub_pos.mpr b)]
  have atMoved : extra M g r d=(r - R) * ((d - g) * (M - d)) := by
    have t := diff r R d; rw [atD, max_eq_right (sub_nonneg.mpr dx.le)] at t; linarith only [t]
  have pos := mul_pos (sub_pos.mpr dx) (sub_pos.mpr dm)
  refine ⟨⟨dx, dm⟩, fun x hx => ⟨hx.2.trans unit, max_le zero_le_one (by linarith [hx.2])⟩,⟨?_, ?_⟩,
    ⟨?_, ?_⟩, ?_, ?_⟩
  · rintro ⟨x, hx, ok⟩; exact (test x hx ok).2.2
  · intro le; exact ⟨d, dl, atMoved ▸ mul_nonneg (sub_nonneg.mpr le) pos.le⟩
  · rintro ⟨x, hx, ok⟩; have t := test x hx ok.le; refine lt_of_le_of_ne t.2.2 ?_
    rintro eq; rw [← eq, tangent x t.1.le] at ok
    exact (not_lt_of_ge (neg_nonpos.mpr (by positivity))) ok
  · intro lt; exact ⟨d, dl, atMoved ▸ mul_pos (sub_pos.mpr lt) pos⟩
  · intro eq x hx; rw [eq]; rcases le_or_gt x g with low|high
    · dsimp [extra]; rw [max_eq_left (sub_nonpos.mpr low)]; have ne : x ≠ d := by linarith
      simp [ne, sq_nonneg]
    · rw [tangent x high.le]
      have non : 0 ≤ ((M + g) * x - 2 * g * M) ^ 2 / (M - g) ^ 2 := by positivity
      refine ⟨neg_nonpos.mpr non, ?_⟩; have nx : x ≠ 0 := (gap.trans high).ne'
      simp only [nx, false_or]
      constructor
      · intro z
        have raw := (div_eq_zero_iff.mp (neg_eq_zero.mp z)).resolve_right (sq_pos_of_pos dg).ne'
        apply mul_right_cancel₀ sum.ne'; linarith only [sq_eq_zero_iff.mp raw, dval]
      · rintro rfl; rw [show (M + g) * d - 2 * g * M=0 by linarith only [dval]]; ring
  · intro hi; have den : 0 < 2 * (1 + r) := by linarith
    have h0 : 2 * g < R * (M - g) :=
      (mul_lt_mul_iff_left₀ dg).1 (by nlinarith only [Rval, mul_pos gap sum])
    have hg : g < h := (lt_div_iff₀ den).2 (by nlinarith only [h0, mul_pos (sub_pos.mpr hi) dg])
    have hm : h < M := (div_lt_iff₀ den).2 (by nlinarith only [mul_nonneg mass dg.le, mp])
    have hval : h * (2 * (1 + r))=r * (M + g) := div_mul_cancel₀ _ den.ne'
    have curve x (xg : g ≤ x) : extra M g r h - extra M g r x=(1 + r) * (x - h) ^ 2 := by
      dsimp [extra]; rw [max_eq_right (sub_nonneg.mpr hg.le), max_eq_right (sub_nonneg.mpr xg)]
      linear_combination (x - h) * hval
    have ph : 0 < extra M g r h := by
      nlinarith only [curve d dx.le, mul_nonneg (by linarith : 0 ≤ 1 + r) (sq_nonneg (d - h)),
        atMoved, mul_pos (sub_pos.mpr hi) pos]
    refine ⟨⟨hg, hm⟩, ph, ?_⟩; intro x hx; rcases le_or_gt g x with xg|low
    · have eq := curve x xg; have ge := mul_nonneg (by linarith : 0 ≤ 1 + r) (sq_nonneg (x - h))
      refine ⟨by linarith,⟨?_, ?_⟩⟩
      · intro same; by_contra ne; have t := sq_pos_of_ne_zero (sub_ne_zero.mpr ne)
        nlinarith only [eq, same, mul_pos (by linarith : 0 < 1 + r) t]
      · rintro rfl; rfl
    · have ez : extra M g r x ≤ 0 := by
        dsimp [extra]; rw [max_eq_left (sub_nonpos.mpr low.le)]; nlinarith [sq_nonneg x]
      have lt := ez.trans_lt ph
      exact ⟨lt.le,⟨fun same => (lt.ne same).elim, fun same => by linarith⟩⟩

end MathlibExt.GameTheory.CouponCrossRedemption
