/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Basic.Real.Basic
import Mathlib.Tactic

/-! # Changing the stock of current cash in dated bargaining -/

@[expose] public noncomputable section
namespace MathlibExt.GameTheory.DatedDivisionPowerBand

/-- **Proportional support for an agreement that allocates cash by date.**
The cash stocks are $a$ now and one later. Valuing later money at $p^2$ and $q^2$
respectively, the parties receive $(a,q^2)$ at this dated division. For every
alternative giving the first party $x$ now and $y$ later, weight the two relative
utility changes by $w$ and $1-w$. Support means this sum never exceeds zero; the
first party's feasible amounts range over $[0,a]$ and $[0,1]$. For positive baseline
utilities this is the supporting inequality of weighted log bargaining. No money
can be shifted between dates and the fallback utilities are zero.

Source: Karlin and Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' 13 December 2016 edition, Example 12.2.2, p. 206, considers division
of a common amount. The dated assets and proportional support test are specified here. -/
def supported (a p q w : ℝ) := ∀ x ∈ Set.Icc (0 : ℝ) a,∀ y ∈ Set.Icc (0 : ℝ) 1,
  w * ((x + p ^ 2 * y - a) / a) + (1 - w) * ((a - x + q ^ 2 * (1 - y) - q ^ 2) / q ^ 2) ≤ 0

/-- **The geometric-mean cash stock hides the widest bargaining-weight interval.**
Assume positive future values $p^2<q^2$ with $0<p<q$. At positive current stock $a$
the same dated split is proportionally supported precisely at weights from
$a/(a+q^2)$ through $a/(a+p^2)$, endpoints included. As $a$ varies the width is
at most $(q-p)/(q+p)$, reached only at $a=pq$. Its exact shortfall equals that
maximum times $(a-pq)^2/((a+p^2)(a+q^2))$. Thus the largest interval insensitive
to bargaining power is attained at an interior stock, not at a missing or dominant
date. The support test itself forces weights into the unit interval.

Source: Karlin and Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' 13 December 2016 edition, Example 12.2.2, p. 206, concerns sharing
a resource. The optimal present endowment and sharp width estimate are derived here. -/
theorem widest (p q : ℝ) (discount : 0 < p ∧ p < q) :
    let low := fun a : ℝ => a / (a + q ^ 2); let high := fun a : ℝ => a / (a + p ^ 2)
    let W := fun a => high a - low a; let M := (q - p) / (q + p)
    (∀ a>0,∀ w, supported a p q w ↔ w ∈ Set.Icc (low a) (high a)) ∧
      ∀ a>0, M - W a=M * (a - p * q) ^ 2 / ((a + p ^ 2) * (a + q ^ 2)) ∧
        W a≤M ∧ (W a=M ↔ a=p * q) := by
  intro low high W M; have pp := discount.1; have qp := pp.trans discount.2
  constructor
  · intro a ap w; have P : 0<a + p ^ 2 := by positivity
    have Q : 0<a + q ^ 2 := by positivity
    have sq := sq_pos_of_pos qp
    have rule x y : (w * ((x + p ^ 2 * y - a) / a)+
        (1 - w) * ((a - x + q ^ 2 * (1 - y) - q ^ 2) / q ^ 2)) * (a * q ^ 2)=
        (w * (a + q ^ 2) - a) * (x - a) + q ^ 2 * (w * (a + p ^ 2) - a) * y := by
      field_simp [ap.ne', qp.ne']; ring
    have scale := mul_pos ap sq; change _ ↔ a / (a + q ^ 2)≤w ∧ w≤a / (a + p ^ 2)
    rw [div_le_iff₀ Q, le_div_iff₀ P]; constructor
    · intro h; have left := mul_nonpos_of_nonpos_of_nonneg
        (h 0 ⟨le_rfl, ap.le⟩ 0 ⟨le_rfl, zero_le_one⟩) scale.le
      have right := mul_nonpos_of_nonpos_of_nonneg
        (h a ⟨ap.le, le_rfl⟩ 1 ⟨zero_le_one, le_rfl⟩) scale.le
      rw [rule] at left right; constructor
      · by_contra no; nlinarith only [left, mul_pos (sub_pos.mpr (lt_of_not_ge no)) ap]
      · by_contra no; nlinarith only [right, mul_pos sq (sub_pos.mpr (lt_of_not_ge no))]
    · rintro ⟨l, r⟩ x hx y hy; by_contra no
      have z := mul_pos (lt_of_not_ge no) scale; rw [rule] at z
      have left := mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr l) (sub_nonpos.mpr hx.2)
      have right := mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonneg_of_nonpos sq.le
        (sub_nonpos.mpr r)) hy.1
      linarith only [z, left, right]
  · intro a ap; have P : 0<a + p ^ 2 := by positivity
    have Q : 0<a + q ^ 2 := by positivity
    have mp : 0<M := div_pos (sub_pos.mpr discount.2) (by positivity)
    have factor : M - W a=M * (a - p * q) ^ 2 / ((a + p ^ 2) * (a + q ^ 2)) := by
      dsimp [M, W, high, low]; field_simp [P.ne', Q.ne', (add_pos qp pp).ne']; ring
    have den := mul_pos P Q
    have positiveGap := div_nonneg (mul_nonneg mp.le (sq_nonneg (a - p * q))) den.le
    refine ⟨factor, by linarith only [factor, positiveGap], ?_⟩
    constructor
    · intro eq; by_contra no
      have pos := div_pos (mul_pos mp (sq_pos_of_ne_zero (sub_ne_zero.mpr no))) den
      linarith only [factor, eq, pos]
    · rintro rfl; rw [sub_self] at factor; norm_num at factor; linarith only [factor]


end MathlibExt.GameTheory.DatedDivisionPowerBand
