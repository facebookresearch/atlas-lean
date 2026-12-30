/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Tactic

/-!
# A follower facing a better model: quality and price competition

Two providers sell versions of qualities $0 < q_L < q_H$ at zero marginal cost. Each user has a type
$\theta$ uniform on $[0, 1]$, buys at most one unit, values a version of quality $q$ sold at price
$p$ at $\theta q - p$, and buys the version of largest positive value, the outside option being
worth $0$. The providers set prices simultaneously. For $0 < q_L < q_H$ the prices
$2q_H(q_H - q_L)/(4q_H - q_L)$ and $q_L(q_H - q_L)/(4q_H - q_L)$ form a price equilibrium, and the
lower provider's profit at these prices, $q_H q_L (q_H - q_L)/(4q_H - q_L)^2$, is largest exactly at
$q_L = 4q_H/7$.

* `demandHigh`, `demandLow`, `profitHigh`, `profitLow`, `IsPriceEquilibrium`: the shares of users
  who buy each version, the profits, and the price equilibrium against every nonnegative price.
* `priceHigh`, `priceLow`, `isPriceEquilibrium_priceHigh_priceLow`: for $0 < q_L < q_H$, the two
  prices form a price equilibrium with profits $4q_H^2(q_H - q_L)/(4q_H - q_L)^2$ and
  $q_H q_L (q_H - q_L)/(4q_H - q_L)^2$.
* `lowProfit`, `highProfit`, `lowProfit_le_and_eq_iff`, `strictAntiOn_highProfit`: for
  $0 < q_L < q_H$, the lower provider earns at most $q_H/48$ at these equilibrium prices, with
  equality exactly at $q_L = 4q_H/7$; for $q_H > 0$ the higher provider's profit at these prices
  decreases strictly in $q_L$ on $(0, q_H)$.
* `qualityProfit`, `quality_equilibrium`: for a largest quality $\bar q > 0$, when qualities in
  $(0, \bar q]$ are chosen before prices, the pair $(\bar q, 4\bar q/7)$ is an equilibrium of the
  quality stage, with profits $7\bar q/48$ and $\bar q/48$; a quality in $(0, 4\bar q/7)$ earns the
  first provider at most $\bar q/84$ against $4\bar q/7$.

**Reading.** Against a frontier model of quality $q_H = 1$, the follower's profit at the price
equilibrium above is largest at the quality $q_L = 4/7$, where the prices are $1/4$ and $1/14$ and
the follower earns $1/48$, a seventh of the leader's $7/48$. A follower of any other quality in
$(0, 1)$ earns strictly less, and the leader's profit decreases strictly as $q_L$ rises in $(0, 1)$.

## References

* J. J. Gabszewicz and J.-F. Thisse, *Price competition, quality and income disparities*, Journal of
  Economic Theory 20(3) (1979), 340–359.
* A. Shaked and J. Sutton, *Relaxing price competition through product differentiation*, Rev. Econ.
  Stud. 49(1) (1982), 3–13.
* J. P. Choi and H. S. Shin, *A comment on a model of vertical product differentiation*, Journal of
  Industrial Economics 40(2) (1992), 229–231.
-/

@[expose] public section

namespace MathlibExt.Economics.QualityCompetition

open MeasureTheory Set

/-- **Users who buy the higher version.** For real qualities $q_H, q_L$ and prices $p_H, p_L$, the
Lebesgue measure of the types $\theta \in [0, 1]$ for whom $\theta q_H - p_H$ is larger than
$\theta q_L - p_L$ and than $0$: the share of users who buy the version of quality $q_H$, for types
uniform on $[0, 1]$.

Source: in substance J. J. Gabszewicz and J.-F. Thisse, *Price competition, quality and income
disparities*, Journal of Economic Theory 20(3) (1979), 340–359. -/
noncomputable def demandHigh (qH qL pH pL : ℝ) : ℝ :=
  volume.real {θ : ℝ | θ ∈ Icc 0 1 ∧ θ * qL - pL < θ * qH - pH ∧ 0 < θ * qH - pH}

/-- **Users who buy the lower version.** For real qualities $q_H, q_L$ and prices $p_H, p_L$, the
Lebesgue measure of the types $\theta \in [0, 1]$ for whom $\theta q_L - p_L$ is larger than
$\theta q_H - p_H$ and than $0$: the share of users who buy the version of quality $q_L$, for types
uniform on $[0, 1]$.

Source: in substance J. J. Gabszewicz and J.-F. Thisse, *Price competition, quality and income
disparities*, Journal of Economic Theory 20(3) (1979), 340–359. -/
noncomputable def demandLow (qH qL pH pL : ℝ) : ℝ :=
  volume.real {θ : ℝ | θ ∈ Icc 0 1 ∧ θ * qH - pH < θ * qL - pL ∧ 0 < θ * qL - pL}

/-- **The higher provider's profit.** Its price times the share of users who buy its version;
marginal costs are zero.

Source: in substance A. Shaked and J. Sutton, *Relaxing price competition through product
differentiation*, Rev. Econ. Stud. 49(1) (1982), 3–13. -/
noncomputable def profitHigh (qH qL pH pL : ℝ) : ℝ := pH * demandHigh qH qL pH pL

/-- **The lower provider's profit.** Its price times the share of users who buy its version;
marginal costs are zero.

Source: in substance A. Shaked and J. Sutton, *Relaxing price competition through product
differentiation*, Rev. Econ. Stud. 49(1) (1982), 3–13. -/
noncomputable def profitLow (qH qL pH pL : ℝ) : ℝ := pL * demandLow qH qL pH pL

/-- **Price equilibrium.** Both prices are nonnegative, and neither provider earns more with another
nonnegative price, the other price held fixed.

Source: in substance A. Shaked and J. Sutton, *Relaxing price competition through product
differentiation*, Rev. Econ. Stud. 49(1) (1982), 3–13. -/
def IsPriceEquilibrium (qH qL pH pL : ℝ) : Prop :=
  0 ≤ pH ∧ 0 ≤ pL ∧ (∀ p, 0 ≤ p → profitHigh qH qL p pL ≤ profitHigh qH qL pH pL) ∧
    ∀ p, 0 ≤ p → profitLow qH qL pH p ≤ profitLow qH qL pH pL

/-- **A price for the higher provider.** The price $2q_H(q_H - q_L)/(4q_H - q_L)$, for real
qualities, $0$ when $4q_H = q_L$ by the convention $x / 0 = 0$; for $0 < q_L < q_H$ it is the higher
provider's price in the price equilibrium proved below.

Source: in substance A. Shaked and J. Sutton, *Relaxing price competition through product
differentiation*, Rev. Econ. Stud. 49(1) (1982), 3–13. -/
noncomputable def priceHigh (qH qL : ℝ) : ℝ := 2 * qH * (qH - qL) / (4 * qH - qL)

/-- **A price for the lower provider.** The price $q_L(q_H - q_L)/(4q_H - q_L)$, for real qualities,
$0$ when $4q_H = q_L$ by the convention $x / 0 = 0$; for $0 < q_L < q_H$ it is the lower provider's
price in the price equilibrium proved below.

Source: in substance A. Shaked and J. Sutton, *Relaxing price competition through product
differentiation*, Rev. Econ. Stud. 49(1) (1982), 3–13. -/
noncomputable def priceLow (qH qL : ℝ) : ℝ := qL * (qH - qL) / (4 * qH - qL)

/-! ### Demands -/

-- The volume of a set squeezed between an open and a closed interval with the same ends.
private theorem volume_eq_of_squeeze {S : Set ℝ} {l u : ℝ} (h1 : Ioo l u ⊆ S) (h2 : S ⊆ Icc l u) :
    volume.real S = max (u - l) 0 := by
  have hS : volume S = ENNReal.ofReal (u - l) := by
    apply le_antisymm
    · calc volume S ≤ volume (Icc l u) := measure_mono h2
        _ = ENNReal.ofReal (u - l) := Real.volume_Icc
    · calc ENNReal.ofReal (u - l) = volume (Ioo l u) := Real.volume_Ioo.symm
        _ ≤ volume S := measure_mono h1
  rw [measureReal_def, hS, ENNReal.toReal_ofReal']

private theorem demandHigh_eq {qH qL : ℝ} (hL : qL < qH) (hH : 0 < qH) (pH pL : ℝ) :
    demandHigh qH qL pH pL =
      max (1 - max 0 (max ((pH - pL) / (qH - qL)) (pH / qH))) 0 := by
  set m := max ((pH - pL) / (qH - qL)) (pH / qH) with hm
  have hd : 0 < qH - qL := by linarith
  have key : ∀ θ : ℝ, (θ * qL - pL < θ * qH - pH ∧ 0 < θ * qH - pH) ↔ m < θ := by
    intro θ
    rw [hm, max_lt_iff, div_lt_iff₀ hd, div_lt_iff₀ hH]
    constructor <;> rintro ⟨h1, h2⟩ <;> constructor <;> linarith
  unfold demandHigh
  apply volume_eq_of_squeeze
  · intro θ ⟨h1, h2⟩
    refine ⟨⟨(le_max_left _ _).trans h1.le, h2.le⟩, (key θ).2 ((le_max_right _ _).trans_lt h1)⟩
  · rintro θ ⟨⟨h0, h1⟩, h2⟩
    exact ⟨max_le h0 ((key θ).1 h2).le, h1⟩

private theorem demandLow_eq {qH qL : ℝ} (hL : qL < qH) (hL0 : 0 < qL) (pH pL : ℝ) :
    demandLow qH qL pH pL =
      max (min 1 ((pH - pL) / (qH - qL)) - max 0 (pL / qL)) 0 := by
  have hd : 0 < qH - qL := by linarith
  have key : ∀ θ : ℝ, (θ * qH - pH < θ * qL - pL ∧ 0 < θ * qL - pL) ↔
      θ < (pH - pL) / (qH - qL) ∧ pL / qL < θ := by
    intro θ
    rw [lt_div_iff₀ hd, div_lt_iff₀ hL0]
    constructor <;> rintro ⟨h1, h2⟩ <;> constructor <;> linarith
  unfold demandLow
  apply volume_eq_of_squeeze
  · rintro θ ⟨h1, h2⟩
    rw [max_lt_iff] at h1
    rw [lt_min_iff] at h2
    exact ⟨⟨h1.1.le, h2.1.le⟩, (key θ).2 ⟨h2.2, h1.2⟩⟩
  · rintro θ ⟨⟨h0, h1⟩, h2⟩
    have := (key θ).1 h2
    exact ⟨max_le h0 this.2.le, le_min h1 this.1.le⟩

/-! ### The price equilibrium -/

-- The bound of an affine profit: `p (K - p) ≤ K² / 4`.
private theorem mul_sub_le (p K : ℝ) : p * (K - p) ≤ K ^ 2 / 4 := by
  have h := four_mul_le_sq_add p (K - p)
  rw [add_sub_cancel] at h
  linarith

/-- **For $0 < q_L < q_H$, the two prices form a price equilibrium.** For qualities $0 < q_L < q_H$,
zero marginal costs and users of type $\theta$ uniform on $[0, 1]$ who buy one unit of largest
positive value $\theta q - p$, the prices $2q_H(q_H - q_L)/(4q_H - q_L)$ and
$q_L(q_H - q_L)/(4q_H - q_L)$ form a price equilibrium, with profits
$4q_H^2(q_H - q_L)/(4q_H - q_L)^2$ and $q_H q_L (q_H - q_L)/(4q_H - q_L)^2$.

Source: in substance A. Shaked and J. Sutton, *Relaxing price competition through product
differentiation*, Rev. Econ. Stud. 49(1) (1982), 3–13. -/
theorem isPriceEquilibrium_priceHigh_priceLow {qH qL : ℝ} (hL0 : 0 < qL) (hL : qL < qH) :
    IsPriceEquilibrium qH qL (priceHigh qH qL) (priceLow qH qL) ∧
      profitHigh qH qL (priceHigh qH qL) (priceLow qH qL) =
        4 * qH ^ 2 * (qH - qL) / (4 * qH - qL) ^ 2 ∧
      profitLow qH qL (priceHigh qH qL) (priceLow qH qL) =
        qH * qL * (qH - qL) / (4 * qH - qL) ^ 2 := by
  have hH : 0 < qH := hL0.trans hL
  have hd : 0 < qH - qL := by linarith
  have hD : 0 < 4 * qH - qL := by linarith
  have hD' : 4 * qH - qL ≠ 0 := hD.ne'
  have hd' : qH - qL ≠ 0 := hd.ne'
  have hH' : qH ≠ 0 := hH.ne'
  have hL' : qL ≠ 0 := hL0.ne'
  set pH := priceHigh qH qL with hpH
  set pL := priceLow qH qL with hpL
  have hpH0 : 0 ≤ pH := by rw [hpH, priceHigh]; positivity
  have hpL0 : 0 ≤ pL := by rw [hpL, priceLow]; positivity
  -- the marginal user types at the equilibrium prices
  have ha : (pH - pL) / (qH - qL) = (2 * qH - qL) / (4 * qH - qL) := by
    rw [hpH, hpL, priceHigh, priceLow]
    field_simp
  have hb : pH / qH = 2 * (qH - qL) / (4 * qH - qL) := by
    rw [hpH, priceHigh]; field_simp
  have hc : pL / qL = (qH - qL) / (4 * qH - qL) := by
    rw [hpL, priceLow]; field_simp
  have hba : 2 * (qH - qL) / (4 * qH - qL) ≤ (2 * qH - qL) / (4 * qH - qL) := by
    rw [div_le_div_iff_of_pos_right hD]; linarith
  have ha1 : (2 * qH - qL) / (4 * qH - qL) ≤ 1 := by
    rw [div_le_one hD]; linarith
  have ha0 : 0 ≤ (2 * qH - qL) / (4 * qH - qL) := by
    apply div_nonneg <;> linarith
  have hc0 : 0 ≤ (qH - qL) / (4 * qH - qL) := div_nonneg hd.le hD.le
  have hdH : demandHigh qH qL pH pL = 2 * qH / (4 * qH - qL) := by
    rw [demandHigh_eq hL hH, ha, hb, max_eq_left hba, max_eq_right ha0]
    have : 1 - (2 * qH - qL) / (4 * qH - qL) = 2 * qH / (4 * qH - qL) := by
      rw [eq_div_iff hD', sub_mul, div_mul_cancel₀ _ hD']; ring
    rw [this, max_eq_left (by positivity)]
  have hdL : demandLow qH qL pH pL = qH / (4 * qH - qL) := by
    rw [demandLow_eq hL hL0, ha, hc, min_eq_right ha1, max_eq_right hc0]
    have : (2 * qH - qL) / (4 * qH - qL) - (qH - qL) / (4 * qH - qL) = qH / (4 * qH - qL) := by
      field_simp; ring
    rw [this, max_eq_left (by positivity)]
  have hPH : profitHigh qH qL pH pL = 4 * qH ^ 2 * (qH - qL) / (4 * qH - qL) ^ 2 := by
    rw [profitHigh, hdH, hpH, priceHigh]; field_simp; ring
  have hPL : profitLow qH qL pH pL = qH * qL * (qH - qL) / (4 * qH - qL) ^ 2 := by
    rw [profitLow, hdL, hpL, priceLow]; field_simp
  refine ⟨⟨hpH0, hpL0, fun p hp => ?_, fun p hp => ?_⟩, hPH, hPL⟩
  · -- the higher provider's best response
    rw [hPH, profitHigh, demandHigh_eq hL hH]
    have hle : max (1 - max 0 (max ((p - pL) / (qH - qL)) (p / qH))) 0 ≤
        max (1 - (p - pL) / (qH - qL)) 0 := by
      apply max_le_max_right
      have h1 := le_max_left ((p - pL) / (qH - qL)) (p / qH)
      have h2 := le_max_right 0 (max ((p - pL) / (qH - qL)) (p / qH))
      linarith
    calc p * max (1 - max 0 (max ((p - pL) / (qH - qL)) (p / qH))) 0
        ≤ p * max (1 - (p - pL) / (qH - qL)) 0 := mul_le_mul_of_nonneg_left hle hp
      _ ≤ (qH - qL + pL) ^ 2 / 4 / (qH - qL) := by
        rcases le_total (1 - (p - pL) / (qH - qL)) 0 with h0 | h0
        · rw [max_eq_right h0, mul_zero]; positivity
        · rw [max_eq_left h0]
          have : p * (1 - (p - pL) / (qH - qL)) = p * (qH - qL + pL - p) / (qH - qL) := by
            rw [eq_div_iff hd', mul_assoc, sub_mul, div_mul_cancel₀ _ hd']; ring
          rw [this]
          exact div_le_div_of_nonneg_right (mul_sub_le p _) hd.le
      _ = 4 * qH ^ 2 * (qH - qL) / (4 * qH - qL) ^ 2 := by
        have e : qH - qL + qL * (qH - qL) / (4 * qH - qL) = 4 * qH * (qH - qL) / (4 * qH - qL) := by
          rw [eq_div_iff hD', add_mul, div_mul_cancel₀ _ hD']; ring
        rw [hpL, priceLow, e, div_pow, div_div, div_div,
          div_eq_div_iff (by positivity) (by positivity)]
        ring
  · -- the lower provider's best response
    rw [hPL, profitLow, demandLow_eq hL hL0]
    have hle : max (min 1 ((pH - p) / (qH - qL)) - max 0 (p / qL)) 0 ≤
        max ((pH - p) / (qH - qL) - p / qL) 0 := by
      apply max_le_max_right
      have h1 := min_le_right 1 ((pH - p) / (qH - qL))
      have h2 := le_max_right 0 (p / qL)
      linarith
    calc p * max (min 1 ((pH - p) / (qH - qL)) - max 0 (p / qL)) 0
        ≤ p * max ((pH - p) / (qH - qL) - p / qL) 0 := mul_le_mul_of_nonneg_left hle hp
      _ ≤ (pH * qL / qH) ^ 2 / 4 * qH / (qL * (qH - qL)) := by
        rcases le_total ((pH - p) / (qH - qL) - p / qL) 0 with h0 | h0
        · rw [max_eq_right h0, mul_zero]; positivity
        · rw [max_eq_left h0]
          have : p * ((pH - p) / (qH - qL) - p / qL) =
              p * (pH * qL / qH - p) * qH / (qL * (qH - qL)) := by
            field_simp; ring
          rw [this]
          apply div_le_div_of_nonneg_right _ (by positivity)
          exact mul_le_mul_of_nonneg_right (mul_sub_le p _) hH.le
      _ = qH * qL * (qH - qL) / (4 * qH - qL) ^ 2 := by
        rw [hpH, priceHigh]; field_simp; ring

/-! ### The quality of the lower provider -/

/-- **The lower provider's profit at the two prices.** Its profit at the prices
$2q_H(q_H - q_L)/(4q_H - q_L)$ and $q_L(q_H - q_L)/(4q_H - q_L)$, for real qualities; for
$0 < q_L < q_H$ these prices form the price equilibrium proved above.

Source: in substance A. Shaked and J. Sutton, *Relaxing price competition through product
differentiation*, Rev. Econ. Stud. 49(1) (1982), 3–13. -/
noncomputable def lowProfit (qH qL : ℝ) : ℝ := profitLow qH qL (priceHigh qH qL) (priceLow qH qL)

/-- **The higher provider's profit at the two prices.** Its profit at the prices
$2q_H(q_H - q_L)/(4q_H - q_L)$ and $q_L(q_H - q_L)/(4q_H - q_L)$, for real qualities; for
$0 < q_L < q_H$ these prices form the price equilibrium proved above.

Source: in substance A. Shaked and J. Sutton, *Relaxing price competition through product
differentiation*, Rev. Econ. Stud. 49(1) (1982), 3–13. -/
noncomputable def highProfit (qH qL : ℝ) : ℝ :=
  profitHigh qH qL (priceHigh qH qL) (priceLow qH qL)

/-- **For $0 < q_L < q_H$, at the prices $2q_H(q_H - q_L)/(4q_H - q_L)$ and
$q_L(q_H - q_L)/(4q_H - q_L)$ the lower provider earns at most $q_H/48$, with equality exactly at
$q_L = 4q_H/7$.** For qualities $0 < q_L < q_H$ and the users and costs of the model, the lower
provider's profit at these prices, which form a price equilibrium, is at most $q_H/48$, and it
equals $q_H/48$ exactly when $q_L = 4q_H/7$.

Source: in substance J. P. Choi and H. S. Shin, *A comment on a model of vertical product
differentiation*, Journal of Industrial Economics 40(2) (1992), 229–231. -/
theorem lowProfit_le_and_eq_iff {qH qL : ℝ} (hL0 : 0 < qL) (hL : qL < qH) :
    lowProfit qH qL ≤ qH / 48 ∧ (lowProfit qH qL = qH / 48 ↔ qL = 4 * qH / 7) := by
  have hD : 0 < 4 * qH - qL := by linarith
  have hD' : 4 * qH - qL ≠ 0 := hD.ne'
  have hH : 0 < qH := hL0.trans hL
  rw [lowProfit, (isPriceEquilibrium_priceHigh_priceLow hL0 hL).2.2]
  have key : qH / 48 - qH * qL * (qH - qL) / (4 * qH - qL) ^ 2 =
      qH * (4 * qH - 7 * qL) ^ 2 / (48 * (4 * qH - qL) ^ 2) := by
    rw [div_sub_div _ _ (by norm_num) (by positivity),
      div_eq_div_iff (by positivity) (by positivity)]
    ring
  have hk : 0 ≤ qH * (4 * qH - 7 * qL) ^ 2 / (48 * (4 * qH - qL) ^ 2) := by positivity
  refine ⟨by linarith, ⟨fun h => ?_, fun h => ?_⟩⟩
  · have h0 : qH * (4 * qH - 7 * qL) ^ 2 / (48 * (4 * qH - qL) ^ 2) = 0 := by linarith
    rw [div_eq_zero_iff] at h0
    rcases h0 with h0 | h0
    · rcases mul_eq_zero.1 h0 with h0 | h0
      · linarith
      · have := pow_eq_zero_iff (n := 2) (by norm_num) |>.1 h0; linarith
    · have : (4 * qH - qL) ^ 2 ≠ 0 := by positivity
      exact absurd h0 (by positivity)
  · subst h
    field_simp
    ring

/-- **For $q_H > 0$, the higher provider's profit at the prices $2q_H(q_H - q_L)/(4q_H - q_L)$ and
$q_L(q_H - q_L)/(4q_H - q_L)$ decreases strictly in the other quality $q_L$ on $(0, q_H)$.** For
$q_H > 0$ and the users and costs of the model, the higher provider's profit at these prices, which
form a price equilibrium, decreases strictly in $q_L$ on $(0, q_H)$.

Source: in substance A. Shaked and J. Sutton, *Relaxing price competition through product
differentiation*, Rev. Econ. Stud. 49(1) (1982), 3–13. -/
theorem strictAntiOn_highProfit {qH : ℝ} (hH : 0 < qH) :
    StrictAntiOn (highProfit qH) (Ioo 0 qH) := by
  intro s hs t ht hst
  rw [highProfit, highProfit, (isPriceEquilibrium_priceHigh_priceLow hs.1 hs.2).2.1,
    (isPriceEquilibrium_priceHigh_priceLow ht.1 ht.2).2.1]
  have hDs : 0 < 4 * qH - s := by linarith [hs.2]
  have hDt : 0 < 4 * qH - t := by linarith [ht.2]
  rw [div_lt_div_iff₀ (by positivity) (by positivity)]
  have hfac : 4 * qH ^ 2 * (qH - s) * (4 * qH - t) ^ 2 - 4 * qH ^ 2 * (qH - t) * (4 * qH - s) ^ 2 =
      4 * qH ^ 2 * ((t - s) * (8 * qH ^ 2 + qH * s + qH * t - s * t)) := by ring
  have hpos : 0 < 8 * qH ^ 2 + qH * s + qH * t - s * t := by
    nlinarith [hs.1, ht.2, mul_lt_mul_of_pos_left ht.2 hs.1]
  have : 0 < 4 * qH ^ 2 * ((t - s) * (8 * qH ^ 2 + qH * s + qH * t - s * t)) :=
    mul_pos (by positivity) (mul_pos (by linarith) hpos)
  linarith

/-! ### The quality stage -/

/-- **A provider's profit as a function of the two qualities.** For a provider of real quality $q$
against quality $q'$: the higher provider's profit at the two prices above if $q > q'$, the lower
provider's profit at these prices if $q < q'$, and $0$ if the qualities are equal; for positive and
distinct qualities these are the profits of the price equilibrium proved above.

Source: in substance A. Shaked and J. Sutton, *Relaxing price competition through product
differentiation*, Rev. Econ. Stud. 49(1) (1982), 3–13. -/
noncomputable def qualityProfit (q q' : ℝ) : ℝ :=
  if q' < q then highProfit q q' else if q < q' then lowProfit q' q else 0

-- The higher provider's profit rises with its own quality.
private theorem highProfit_lt {qL s t : ℝ} (hL0 : 0 < qL) (hs : qL < s) (hst : s < t) :
    highProfit s qL < highProfit t qL := by
  rw [highProfit, highProfit, (isPriceEquilibrium_priceHigh_priceLow hL0 hs).2.1,
    (isPriceEquilibrium_priceHigh_priceLow hL0 (hs.trans hst)).2.1]
  have hDs : 0 < 4 * s - qL := by linarith
  have hDt : 0 < 4 * t - qL := by linarith
  rw [div_lt_div_iff₀ (by positivity) (by positivity)]
  set x := s - qL with hx
  set y := t - s with hy
  have hx0 : 0 < x := by linarith
  have hy0 : 0 < y := by linarith
  have hfac : 4 * t ^ 2 * (t - qL) * (4 * s - qL) ^ 2 - 4 * s ^ 2 * (s - qL) * (4 * t - qL) ^ 2 =
      4 * y * (9 * qL ^ 4 + 36 * qL ^ 3 * x + 18 * qL ^ 3 * y + 59 * qL ^ 2 * x ^ 2 +
        59 * qL ^ 2 * x * y + 9 * qL ^ 2 * y ^ 2 + 48 * qL * x ^ 3 + 72 * qL * x ^ 2 * y +
        24 * qL * x * y ^ 2 + 16 * x ^ 4 + 32 * x ^ 3 * y + 16 * x ^ 2 * y ^ 2) := by
    rw [hx, hy]; ring
  have : 0 < 4 * y * (9 * qL ^ 4 + 36 * qL ^ 3 * x + 18 * qL ^ 3 * y + 59 * qL ^ 2 * x ^ 2 +
        59 * qL ^ 2 * x * y + 9 * qL ^ 2 * y ^ 2 + 48 * qL * x ^ 3 + 72 * qL * x ^ 2 * y +
        24 * qL * x * y ^ 2 + 16 * x ^ 4 + 32 * x ^ 3 * y + 16 * x ^ 2 * y ^ 2) := by positivity
  linarith

/-- **For a largest quality $\bar q > 0$, the qualities $(\bar q, 4\bar q/7)$ form an equilibrium of
the quality stage.** For $\bar q > 0$, when each provider chooses a quality in $(0, \bar q]$ and
then prices are set at the equilibrium prices above (profits $0$ for equal qualities), no quality
in $(0, \bar q]$ earns the first provider more than $\bar q$ against $4\bar q/7$, and no quality in
$(0, \bar q]$ earns the second provider more than $4\bar q/7$ against $\bar q$. The two profits are
$7\bar q/48$ and $\bar q/48$, and a quality in $(0, 4\bar q/7)$ earns the first provider at most
$\bar q/84$ against $4\bar q/7$.

Source: in substance J. P. Choi and H. S. Shin, *A comment on a model of vertical product
differentiation*, Journal of Industrial Economics 40(2) (1992), 229–231, for the lower quality
$4\bar q/7$; the quality stage with a largest quality is derived here. -/
theorem quality_equilibrium {Q : ℝ} (hQ : 0 < Q) :
    (∀ q ∈ Ioc 0 Q, qualityProfit q (4 * Q / 7) ≤ qualityProfit Q (4 * Q / 7)) ∧
      (∀ q ∈ Ioc 0 Q, qualityProfit q Q ≤ qualityProfit (4 * Q / 7) Q) ∧
      qualityProfit Q (4 * Q / 7) = 7 * Q / 48 ∧ qualityProfit (4 * Q / 7) Q = Q / 48 ∧
      ∀ q ∈ Ioo 0 (4 * Q / 7), qualityProfit q (4 * Q / 7) ≤ Q / 84 := by
  have h47 : 4 * Q / 7 < Q := by linarith
  have h470 : 0 < 4 * Q / 7 := by positivity
  have hhigh : qualityProfit Q (4 * Q / 7) = 7 * Q / 48 := by
    rw [qualityProfit, ite_eq_left h47, highProfit,
      (isPriceEquilibrium_priceHigh_priceLow h470 h47).2.1]
    field_simp
    norm_num
  have hlow : qualityProfit (4 * Q / 7) Q = Q / 48 := by
    rw [qualityProfit, ite_eq_right (not_lt.2 h47.le), ite_eq_left h47]
    exact (lowProfit_le_and_eq_iff h470 h47).2.2 rfl
  have hleap : ∀ q ∈ Ioo 0 (4 * Q / 7), qualityProfit q (4 * Q / 7) ≤ Q / 84 := by
    intro q hq
    rw [qualityProfit, ite_eq_right (not_lt.2 hq.2.le), ite_eq_left hq.2]
    have := (lowProfit_le_and_eq_iff hq.1 hq.2).1
    linarith
  refine ⟨fun q hq => ?_, fun q hq => ?_, hhigh, hlow, hleap⟩
  · rw [hhigh]
    rcases lt_trichotomy q (4 * Q / 7) with h | h | h
    · linarith [hleap q ⟨hq.1, h⟩]
    · rw [qualityProfit, h, ite_eq_right (lt_irrefl _), ite_eq_right (lt_irrefl _)]; positivity
    · rw [qualityProfit, ite_eq_left h]
      rcases hq.2.lt_or_eq with h' | h'
      · have := highProfit_lt h470 h h'
        have e : highProfit Q (4 * Q / 7) = 7 * Q / 48 := by
          rw [← hhigh, qualityProfit, ite_eq_left h47]
        linarith
      · rw [h', ← hhigh, qualityProfit, ite_eq_left h47]
  · rw [hlow]
    rcases hq.2.lt_or_eq with h | h
    · rw [qualityProfit, ite_eq_right (not_lt.2 h.le), ite_eq_left h]
      exact (lowProfit_le_and_eq_iff hq.1 h).1
    · rw [qualityProfit, h, ite_eq_right (lt_irrefl _), ite_eq_right (lt_irrefl _)]; positivity

end MathlibExt.Economics.QualityCompetition
