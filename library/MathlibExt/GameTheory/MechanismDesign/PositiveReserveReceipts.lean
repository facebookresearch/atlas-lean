/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Basic.Real.Basic
import Mathlib.Tactic

/-! # When a strictly positive reserve has no revenue maximizer -/

@[expose] public noncomputable section
namespace MathlibExt.GameTheory.PositiveReserveReceipts

/-- **Cash receipts from two proportional-allocation bidders.** The high bidder values
the whole good at one and the low bidder at $0<w<1/2$. Take as input the clipped
expenditure response at positive total pool $t$: a bidder of value $v$ spends
$\max(0,t-t^2/v)$, and $R(t)$ is the total spent. When $R(t)≤t$ the residual $t-R(t)$ is
a feasible seller bid. It enters the pool denominator but is not money received. A positive
seller bid dilutes each positive bidder share. A strictly positive seller reserve therefore
means $R(t)<t$.

Source: Karlin and Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' 13 December 2016 edition, Definition 4.3.4, p. 83, compares individual
choices. The clipped spending responses are inputs to the reserve-design question here. -/
def receipts (w t : ℝ) := max 0 (t - t ^ 2) + max 0 (t - t ^ 2 / w)

/-- **Excluding the small bidder can be optimal, but an optimal reserve need not exist.**
Let the smaller value be strictly between zero and one half. Among strictly positive
reserves the least upper bound on cash receipts is the larger of one quarter and
$w/(1+w)$. It is achieved precisely when $w≤1/3$, and then only at total pool one
half, with the low bidder excluded and a seller reserve of one quarter. For larger
$w$, no admissible reserve achieves the bound; strictly positive reserves can get
arbitrarily close. The zero-reserve contest is not in the choice set.

Source: Karlin and Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' 13 December 2016 edition, Definition 4.3.4, p. 83, concerns payoff
comparisons. The possibly unattained supremum and the sharp exclusion threshold are derived here. -/
theorem design (w : ℝ) (small : w ∈ Set.Ioo 0 (1 / 2)) :
    let z := w / (1 + w); let R := receipts w; let ok := fun t : ℝ => 0<t ∧ R t<t
    let H := max (1 / 4 : ℝ) z
    IsLUB {u | ∃ t, ok t ∧ R t=u} H ∧
      (∀ t, ok t → (R t=H ↔ w≤1 / 3 ∧ t=1 / 2)) ∧ ok (1 / 2) ∧ R (1 / 2)=1 / 4 := by
  intro z R ok H; have wp := small.1; have den : 0<1 + w := by linarith
  have zp : 0<z := div_pos wp den
  have mult : z * (1 + w)=w := div_mul_cancel₀ _ den.ne'
  have zw : z<w := by nlinarith only [mult, mul_pos zp wp]
  have quarter : z≤1 / 4 ↔ w≤1 / 3 := by rw [div_le_iff₀ den]; constructor <;> intro h <;> linarith
  have active t (tp : 0<t) (tw : t≤w) :
      w * R t=2 * w * t - (1 + w) * t ^ 2 := by
    have a : 0≤t - t ^ 2 := by
      nlinarith only [mul_nonneg tp.le (show 0≤1 - t by linarith only [tw, small.2])]
    have b : 0≤t - t ^ 2 / w := sub_nonneg.mpr ((div_le_iff₀ wp).2 (by
      nlinarith only [mul_nonneg tp.le (sub_nonneg.mpr tw)]))
    dsimp [R, receipts]; rw [max_eq_right a, max_eq_right b]; field_simp; ring
  have band t (tp : 0<t) (tw : t≤w) :
      (ok t ↔ z<t) ∧ z * (z - R t)=(t - z) ^ 2 := by
    have e := active t tp tw
    have id : (1 + w) * (t - z)=t * (1 + w) - w := by linear_combination -mult
    have k : w * (t - R t)=t * ((1 + w) * (t - z)) := by linear_combination -e - t * id
    constructor
    · change (0<t ∧ R t<t) ↔ z<t; constructor
      · rintro ⟨_, h⟩; by_contra! no
        have neg := mul_nonpos_of_nonneg_of_nonpos tp.le
            (mul_nonpos_of_nonneg_of_nonpos den.le (sub_nonpos.mpr no))
        nlinarith only [k, mul_pos wp (sub_pos.mpr h), neg]
      · intro lt; refine ⟨tp, ?_⟩; by_contra! no
        nlinarith only [k, mul_pos tp (mul_pos den (sub_pos.mpr lt)),
          mul_nonpos_of_nonneg_of_nonpos wp.le (sub_nonpos.mpr no)]
    · apply (mul_left_cancel₀ wp.ne'); linear_combination -z * e + t ^ 2 * mult
  have outside t (wt : w≤t) : R t=max 0 (t - t ^ 2) := by
    have nn : 0≤t := wp.le.trans wt
    have b : t - t ^ 2 / w≤0 := sub_nonpos.mpr ((le_div_iff₀ wp).2 (by
      nlinarith only [mul_nonneg nn (sub_nonneg.mpr wt)]))
    dsimp [R, receipts]; rw [max_eq_left b, add_zero]
  have half : R (1 / 2)=1 / 4 := by rw [outside _ small.2.le]; norm_num
  have works : ok (1 / 2) := ⟨by norm_num, by rw [half]; norm_num⟩
  have single t (wt : w≤t) : R t≤1 / 4 ∧ (R t=1 / 4 → t=1 / 2) := by
    rw [outside _ wt]; constructor
    · apply max_le (by norm_num); nlinarith only [sq_nonneg (t - 1 / 2)]
    · intro h; rcases le_or_gt (t - t ^ 2) 0 with l|l
      · rw [max_eq_left l] at h; norm_num at h
      · rw [max_eq_right l.le] at h; by_contra ne
        nlinarith only [h, sq_pos_of_ne_zero (sub_ne_zero.mpr ne)]
  have under t (feas : ok t) (tw : t≤w) : R t<z := by
    have b := band t feas.1 tw; have lt := b.1.1 feas
    by_contra! no; nlinarith only [b.2, sq_pos_of_ne_zero (sub_ne_zero.mpr lt.ne'),
      mul_nonpos_of_nonneg_of_nonpos zp.le (sub_nonpos.mpr no)]
  have up t (ft : ok t) : R t≤H := by
    rcases le_total t w with l|l
    · exact (under t ft l).le.trans (le_max_right ..)
    · exact (single t l).1.trans (le_max_left ..)
  refine ⟨⟨?_, ?_⟩, ?_, works, half⟩
  · rintro _ ⟨t, ft, rfl⟩; exact up t ft
  · intro B bound
    have q := bound (show R (1 / 2) ∈ _ from ⟨_, works, rfl⟩)
    rw [half] at q; apply max_le q
    by_contra! short
    let e := min (w - z) (min z (z - B)) / 2
    have ep : 0<e := by dsimp [e]; positivity
    have twice : 2 * e=min (w - z) (min z (z - B)) := by dsimp [e]; ring
    have ml := min_le_left (w - z) (min z (z - B))
    have mr := min_le_right (w - z) (min z (z - B))
    have ez : e<z := by linarith only [ep, twice, mr, min_le_left z (z - B)]
    have ew : z + e≤w := by linarith only [ep, twice, ml]
    have eb : e<z - B := by linarith only [ep, twice, mr, min_le_right z (z - B)]
    have b := band (z + e) (add_pos zp ep) ew
    have h := bound (show R (z + e) ∈ _ from ⟨_, b.1.2 (by linarith only [ep]), rfl⟩)
    nlinarith only [b.2, mul_pos ep (sub_pos.mpr ez), mul_pos zp (sub_pos.mpr eb),
      mul_le_mul_of_nonneg_left h zp.le]
  · intro t ft; constructor
    · intro eq; rcases le_or_gt t w with l|l
      · exact ((under t ft l).not_ge (eq ▸ le_max_right ..)).elim
      · have v := single t l.le; have top : R t=1 / 4 := le_antisymm v.1 (eq ▸ le_max_left ..)
        exact ⟨quarter.1 ((le_max_right (1 / 4) z).trans (eq ▸ v.1)), v.2 top⟩
    · rintro ⟨l, rfl⟩; rw [half]; exact (max_eq_left (quarter.2 l)).symm

end MathlibExt.GameTheory.PositiveReserveReceipts
