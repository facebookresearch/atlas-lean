/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.NumberTheory.HigherANumbersLatticeCountSums
public import MathlibExt.NumberTheory.HigherANumbersPeriodicSumSumHigherANumberDeltaPeriodic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# The linear coefficient at `τ` and the `δ` sums between the `γ`- and `τ`-cutoffs

`deltaZeroSumCorrection_average_towerTau` shows that the coefficient of `n` in Proposition 5
(`sum_higherANumberDelta_periodic`) vanishes at `x = τ = (p + 1)/d`.
`sum_higherANumberDelta_Ioc_towerGamma_towerTau` subtracts Proposition 5 at `γ` from
Proposition 5 at `τ`, for every natural number `r`, and `sum_higherANumberDelta_difference` is its
case `r ≥ 1`.

## Implementation notes

Write `T = τ_D` and `y = τ⁻¹ = d/(p + 1)`. Since `p` divides neither `d` nor `p + 1`, the delay
of `y` is `0`, and since `y (p ^ 2 - 1) = d (p - 1)` is an integer, its period `L` is `1` or `2`
(`den_mul_zpow_mul_pow_sub_one_eq_one_iff`). Moreover `⌊y p⌋ = d - 1` and `⌊y p ^ 2⌋ = d (p - 1)`,
so the first two base-`p` digits of `y` are `d - 1` and `p - d`, and the correction `F_y` of
Lemma 9 sums `δ₀(k) - c` over `1 ≤ k ≤ d - 1` at `e = 1` and over `1 ≤ k ≤ T p - d` at `e = 2`,
where `c = (1/2)(1 - 1/p)(1 - 1/T)`; for the second, `T` divides `d`, so
`d (p - 1) ≡ T p - d (mod T p)`. When `L = 1` the digits and `F_y` repeat from the first index on
(`basePDigit_eventually_periodic_iff`, Proposition 5), so in either case both averages are the
means of their first two values.

By both reflections of `δ` (`higherANumberDelta_reflection`), `δ₀(k) = δ₀(T p - d + k)` for
`1 ≤ k ≤ d - 1`. Hence the two sums of `δ₀` together run over `1 ≤ k ≤ T p`, the last term
`δ₀(T p)` being `0`, and Proposition 2 (`higherANumberDeltaZero_average`) gives
`F_y(1) + F_y(2) = c`. The average digit is `(p - 1)/2`, so both terms of Proposition 6 are
`(1/4)(1 - 1/p)(1 - 1/T)`.

For the δ sums, `γ = τ + (p - 1) r / d` differs from `τ` by a natural number, so it has the same
denominator, and Proposition 5 applies at both. The difference of the two is the sum over
`⌊p ^ n/γ⌋ < i ≤ ⌊p ^ n/τ⌋`, Proposition 6 removes the linear term of `τ`, and the difference of
the two periodic remainders repeats with period `lcm(L_{τ⁻¹}, L_{γ⁻¹})` from `D_{γ⁻¹}` on, since
`D_{τ⁻¹} = 0`. Nothing uses `r ≥ 1`.

## References

* [Jeremy Booher, Jack Hsieh, Rakesh Rivera, Vincent Tran, James Upton, and Carol Wu,
  *Higher a-Numbers in `ℤ_p`-Towers via Counting Lattice Points* (Proposition 6 and
  Corollary 5)][booher2026higheranumbers]
-/

open Finset

namespace MetaMathlibExt

namespace HigherANumbersTauAverage

-- `d` is positive and less than `p`, and `τ_D` is positive and divides `d`.
private lemma d_facts (p d : ℕ) [Fact p.Prime] (hd : d ∣ p - 1) :
    0 < d ∧ d < p ∧ tauDen p d ∣ d ∧ 0 < tauDen p d := by
  have hp : p.Prime := Fact.out
  have hpred : 0 < p - 1 := Nat.sub_pos_of_lt hp.one_lt
  have hd0 : 0 < d := Nat.pos_of_dvd_of_pos hd hpred
  have hdlt : d < p := (Nat.le_of_dvd hpred hd).trans_lt (by omega)
  have hT : tauDen p d ∣ d := (towerTau_mul_integral_iff p d d).mp ⟨(p : ℤ) + 1, by
    rw [towerTau_eq, div_mul_cancel₀ _ (Nat.cast_ne_zero.mpr hd0.ne')]
    push_cast
    ring⟩
  exact ⟨hd0, hdlt, hT, (towerTau p d).den_pos⟩

private lemma towerTau_inv_eq (p d : ℕ) : (towerTau p d)⁻¹ = (d : ℚ) / ((p : ℚ) + 1) := by
  rw [towerTau_eq, inv_div]

private lemma towerTau_pos (p d : ℕ) [Fact p.Prime] (hd : d ∣ p - 1) : 0 < towerTau p d := by
  rw [towerTau_eq]
  exact div_pos (by positivity) (by exact_mod_cast (d_facts p d hd).1)

-- `p` does not divide `τ_D`, so the prime-to-`p` part of the denominator of `τ` is `τ_D`.
private lemma primeToPDen_towerTau (p d : ℕ) [Fact p.Prime] (hd : d ∣ p - 1) :
    primeToPDen p (towerTau p d) = tauDen p d := by
  obtain ⟨hd0, hdlt, hT, -⟩ := d_facts p d hd
  have hnot : ¬ p ∣ (towerTau p d).den := fun h =>
    Nat.not_dvd_of_pos_of_lt hd0 hdlt (h.trans hT)
  simp only [primeToPDen, tauDen, Nat.padicValNat_def, multiplicity_eq_zero_of_not_dvd hnot,
    pow_zero, Nat.div_one]

-- `v_p(τ⁻¹) = 0`, as `p` divides neither `d` nor `p + 1`.
private lemma basePDelay_towerTau_inv (p d : ℕ) [Fact p.Prime] (hd : d ∣ p - 1) :
    basePDelay p (towerTau p d)⁻¹ = 0 := by
  have hp : p.Prime := Fact.out
  obtain ⟨hd0, hdlt, -, -⟩ := d_facts p d hd
  have h1 : ¬ p ∣ d := Nat.not_dvd_of_pos_of_lt hd0 hdlt
  have h2 : ¬ p ∣ p + 1 := fun h =>
    hp.one_lt.ne' (Nat.dvd_one.mp ((Nat.dvd_add_right (dvd_refl p)).mp h))
  have e1 : padicValRat p (d : ℚ) = 0 := by
    rw [← padicValRat_of_nat, multiplicity_eq_zero_of_not_dvd h1, Nat.cast_zero]
  have e2 : padicValRat p ((p : ℚ) + 1) = 0 := by
    rw [show (p : ℚ) + 1 = ((p + 1 : ℕ) : ℚ) by push_cast; ring, ← padicValRat_of_nat,
      multiplicity_eq_zero_of_not_dvd h2, Nat.cast_zero]
  have hd0' : (d : ℚ) ≠ 0 := by exact_mod_cast hd0.ne'
  have hp1 : (p : ℚ) + 1 ≠ 0 := by positivity
  rw [basePDelay, towerTau_inv_eq, padicValRat.div hd0' hp1, e1, e2, sub_zero, neg_zero]

-- The period of `τ⁻¹` divides `2`, as `τ⁻¹ (p ^ 2 - 1) = d (p - 1)` is an integer.
private lemma basePPeriod_towerTau_inv (p d : ℕ) [Fact p.Prime] (hd : d ∣ p - 1) :
    basePPeriod p (towerTau p d)⁻¹ = 1 ∨ basePPeriod p (towerTau p d)⁻¹ = 2 := by
  have hp : p.Prime := Fact.out
  have hy : 0 < (towerTau p d)⁻¹ := inv_pos.mpr (towerTau_pos p d hd)
  have hint : (towerTau p d)⁻¹ * (p : ℚ) ^ (0 : ℤ) * ((p : ℚ) ^ 2 - 1) =
      ((d * (p - 1) : ℕ) : ℚ) := by
    have hp1 : (p : ℚ) + 1 ≠ 0 := by positivity
    rw [towerTau_inv_eq, zpow_zero, mul_one, Nat.cast_mul, Nat.cast_sub hp.one_le, Nat.cast_one]
    field_simp
    ring
  have h := (den_mul_zpow_mul_pow_sub_one_eq_one_iff p hy 0 (L := 2) (by norm_num)).mp
    (by rw [hint]; exact Rat.den_natCast _)
  exact (Nat.dvd_prime Nat.prime_two).mp h.1

-- `⌊τ⁻¹ p⌋ = d - 1` and `⌊τ⁻¹ p ^ 2⌋ = d (p - 1)`.
private lemma floor_towerTau_inv (p d : ℕ) [Fact p.Prime] (hd : d ∣ p - 1) :
    ⌊(towerTau p d)⁻¹ * (p : ℚ) ^ 1⌋₊ = d - 1 ∧
      ⌊(towerTau p d)⁻¹ * (p : ℚ) ^ 2⌋₊ = d * (p - 1) := by
  have hp : p.Prime := Fact.out
  obtain ⟨hd0, hdlt, -, -⟩ := d_facts p d hd
  have hdQ : (1 : ℚ) ≤ d := by exact_mod_cast hd0
  have hdp : (d : ℚ) + 1 ≤ p := by exact_mod_cast hdlt
  have hp1 : (0 : ℚ) < (p : ℚ) + 1 := by positivity
  have hy0 : (0 : ℚ) ≤ (towerTau p d)⁻¹ := (inv_pos.mpr (towerTau_pos p d hd)).le
  rw [towerTau_inv_eq]
  constructor
  · rw [Nat.floor_eq_iff (by positivity), Nat.cast_sub hd0, Nat.cast_one, pow_one,
      div_mul_eq_mul_div, le_div_iff₀ hp1, div_lt_iff₀ hp1]
    constructor <;> nlinarith
  · rw [Nat.floor_eq_iff (by positivity), Nat.cast_mul, Nat.cast_sub hp.one_le, Nat.cast_one,
      div_mul_eq_mul_div, le_div_iff₀ hp1, div_lt_iff₀ hp1]
    constructor <;> nlinarith

-- The first two base-`p` digits of `τ⁻¹` are `d - 1` and `p - d`.
private lemma basePDigit_towerTau_inv (p d : ℕ) [Fact p.Prime] (hd : d ∣ p - 1) :
    basePDigit p (towerTau p d)⁻¹ (-1) = (d : ℤ) - 1 ∧
      basePDigit p (towerTau p d)⁻¹ (-2) = (p : ℤ) - d := by
  have hp : p.Prime := Fact.out
  obtain ⟨hd0, hdlt, -, -⟩ := d_facts p d hd
  obtain ⟨h1, h2⟩ := floor_towerTau_inv p d hd
  have hy0 : (0 : ℚ) ≤ (towerTau p d)⁻¹ := (inv_pos.mpr (towerTau_pos p d hd)).le
  have hp0 : (0 : ℤ) < p := by exact_mod_cast hp.pos
  constructor
  · rw [basePDigit_neg_eq_floor_emod, zpow_one, ← pow_one (p : ℚ),
      ← Int.natCast_floor_eq_floor (by positivity), h1, Nat.cast_sub hd0, Nat.cast_one]
    exact Int.emod_eq_of_lt (by omega) (by omega)
  · rw [basePDigit_neg_eq_floor_emod, show (2 : ℤ) = ((2 : ℕ) : ℤ) by rfl, zpow_natCast,
      ← Int.natCast_floor_eq_floor (by positivity), h2, Nat.cast_mul, Nat.cast_sub hp.one_le,
      Nat.cast_one]
    have : (d : ℤ) * ((p : ℤ) - 1) = (p - d) + p * (d - 1) := by ring
    rw [this, Int.add_mul_emod_self_left]
    exact Int.emod_eq_of_lt (by omega) (by omega)

-- `d (p - 1) ≡ τ_D p - d (mod τ_D p)`, since `τ_D` divides `d`.
private lemma mul_pred_mod (p d : ℕ) [Fact p.Prime] (hd : d ∣ p - 1) :
    d * (p - 1) % (tauDen p d * p) = tauDen p d * p - d := by
  have hp : p.Prime := Fact.out
  obtain ⟨hd0, hdlt, ⟨a, ha⟩, hT0⟩ := d_facts p d hd
  set T := tauDen p d
  have ha0 : 0 < a := Nat.pos_of_ne_zero (by rintro rfl; simp at ha; omega)
  have hTp : d ≤ T * p := by
    have : p ≤ T * p := Nat.le_mul_of_pos_left p hT0
    omega
  have hTa : T * a ≤ T * p := by rw [← ha]; exact hTp
  have key : d * (p - 1) = (T * p - d) + T * p * (a - 1) := by
    rw [ha]
    zify [hp.one_le, hTa, ha0]
    ring
  rw [key, Nat.add_mul_mod_self_left]
  exact Nat.mod_eq_of_lt (by omega)

-- The correction `F_{τ⁻¹}` at `e = 1` and `e = 2`.
private lemma deltaZeroSumCorrection_one_two (p d : ℕ) [Fact p.Prime] (hd : d ∣ p - 1) :
    deltaZeroSumCorrection p d (towerTau p d)⁻¹ 1 =
        ∑ k ∈ Icc 1 (d - 1), ((higherANumberDeltaZero p d k : ℚ) -
          1 / 2 * (1 - 1 / (p : ℚ)) * (1 - 1 / (tauDen p d : ℚ))) ∧
      deltaZeroSumCorrection p d (towerTau p d)⁻¹ 2 =
        ∑ k ∈ Icc 1 (tauDen p d * p - d), ((higherANumberDeltaZero p d k : ℚ) -
          1 / 2 * (1 - 1 / (p : ℚ)) * (1 - 1 / (tauDen p d : ℚ))) := by
  obtain ⟨hd0, hdlt, -, hT0⟩ := d_facts p d hd
  obtain ⟨h1, h2⟩ := floor_towerTau_inv p d hd
  have hTp : p ≤ tauDen p d * p := Nat.le_mul_of_pos_left p hT0
  refine ⟨?_, ?_⟩
  · rw [deltaZeroSumCorrection, h1, Nat.mod_eq_of_lt (by omega)]
  · rw [deltaZeroSumCorrection, h2, mul_pred_mod p d hd]

-- `δ₀(k) = δ₀(τ_D p - d + k)` for `1 ≤ k < d`, from both reflections of `δ`.
private lemma deltaZero_shift (p d : ℕ) [Fact p.Prime] (hd : d ∣ p - 1) {k : ℕ} (hk1 : 1 ≤ k)
    (hk : k < d) :
    higherANumberDeltaZero p d k = higherANumberDeltaZero p d (tauDen p d * p - d + k) := by
  have hp : p.Prime := Fact.out
  obtain ⟨hd0, hdlt, hT, hT0⟩ := d_facts p d hd
  obtain ⟨r1, r2, r3, r4⟩ := higherANumberDelta_reflection p d hd
  set T := tauDen p d
  have hTp : p ≤ T * p := Nat.le_mul_of_pos_left p hT0
  set i := d - k with hi
  have hik : k = d - i := by omega
  have hTpi : T * p - d + k = T * p - i := by omega
  have hpi : ¬ p ∣ i := Nat.not_dvd_of_pos_of_lt (by omega) (by omega)
  have hpk : ¬ p ∣ k := Nat.not_dvd_of_pos_of_lt (by omega) (by omega)
  have hpTi : ¬ p ∣ T * p - i := fun h => hpi (by
    have h' := Nat.dvd_sub (dvd_mul_left p T) h
    rwa [Nat.sub_sub_self (by omega)] at h')
  rw [hTpi, higherANumberDeltaZero_eq_of_not_dvd hpk, higherANumberDeltaZero_eq_of_not_dvd hpTi]
  by_cases hTi : T ∣ i
  · have e1 := (r2 i (by omega) hpi hTi).2
    have hTk : T ∣ k := by
      rw [hik]
      exact Nat.dvd_sub hT hTi
    rw [e1, r4 k hk hpk hTk]
  · have e1 := r1 i (by omega) hpi hTi
    have e2 := r3 i (by omega) hpi hTi
    rw [← hik] at e2
    omega

-- The sums of `δ₀` over `1 ≤ k ≤ d - 1` and `1 ≤ k ≤ τ_D p - d` add up to the sum over a period.
private lemma sum_deltaZero_split (p d : ℕ) [Fact p.Prime] (hd : d ∣ p - 1) :
    (∑ k ∈ Icc 1 (d - 1), (higherANumberDeltaZero p d k : ℚ)) +
        ∑ k ∈ Icc 1 (tauDen p d * p - d), (higherANumberDeltaZero p d k : ℚ) =
      ∑ k ∈ Icc 1 (tauDen p d * p), (higherANumberDeltaZero p d k : ℚ) := by
  obtain ⟨hd0, hdlt, -, hT0⟩ := d_facts p d hd
  have hTp : p ≤ tauDen p d * p := Nat.le_mul_of_pos_left p hT0
  have hIcc (f : ℕ → ℚ) (m : ℕ) : ∑ k ∈ Icc 1 m, f k = ∑ k ∈ range m, f (k + 1) := by
    rw [← Ico_add_one_right_eq_Icc, sum_Ico_eq_sum_range]
    simp [add_comm]
  have hsplit : tauDen p d * p = (tauDen p d * p - d) + (d - 1) + 1 := by omega
  have hR : ∑ k ∈ range (tauDen p d * p), (higherANumberDeltaZero p d (k + 1) : ℚ) =
      ∑ k ∈ range (tauDen p d * p - d), (higherANumberDeltaZero p d (k + 1) : ℚ) +
        ∑ k ∈ range (d - 1), (higherANumberDeltaZero p d ((tauDen p d * p - d) + k + 1) : ℚ) +
        (higherANumberDeltaZero p d ((tauDen p d * p - d) + (d - 1) + 1) : ℚ) := by
    conv_lhs => rw [hsplit]
    rw [sum_range_succ, sum_range_add]
  have hlast : higherANumberDeltaZero p d ((tauDen p d * p - d) + (d - 1) + 1) = 0 := by
    rw [← hsplit]
    exact higherANumberDeltaZero_eq_zero_of_dvd (dvd_mul_left p _)
  have hmid :
      ∑ k ∈ range (d - 1), (higherANumberDeltaZero p d ((tauDen p d * p - d) + k + 1) : ℚ) =
        ∑ k ∈ range (d - 1), (higherANumberDeltaZero p d (k + 1) : ℚ) := by
    refine sum_congr rfl fun k hk => ?_
    rw [mem_range] at hk
    rw [deltaZero_shift p d hd (k := k + 1) (by omega) (by omega), add_assoc]
  rw [hIcc, hIcc, hIcc, hR, hlast, hmid]
  push_cast
  ring

end HigherANumbersTauAverage

open HigherANumbersTauAverage in
/-- **The linear coefficient of Proposition 5 vanishes at $\tau$.** Let $p$ be a prime and $d$ a
divisor of $p - 1$, let $\tau = (p + 1)/d$, and let $\tau_D$ be the denominator of $\tau$ in
lowest terms. Let $L$ be the order of $p$ modulo the prime-to-$p$ part of the denominator of
$\tau^{-1}$ (the period of the base-$p$ expansion of $\tau^{-1}$), and let $\overline{\tau^{-1}}$
be the average of the repeating base-$p$ digits of $\tau^{-1}$. For $e \ge 0$ let
$F_{\tau^{-1}}(e) = \sum_{k=1}^{\lfloor \tau^{-1} p^e \rfloor \bmod \tau_D p}
(\delta_0(k) - \frac12 (1 - 1/p)(1 - 1/\tau_D))$, where $\delta_0(k)$ is $0$ if $p \mid k$ and
$\delta(k)$ otherwise, $\delta$ being the rounding indicator. Then
$$\frac1L \sum_{e=1}^{L} F_{\tau^{-1}}(e) - \frac{\overline{\tau^{-1}}}{2p} (1 - 1/\tau_D) = 0.$$

This says that the linear coefficient in Proposition 5 vanishes at $\tau$; the delay of
$\tau^{-1}$ is $0$, so the average of $F_{\tau^{-1}}$ is taken over $1 \le e \le L$.

Source: Jeremy Booher, Jack Hsieh, Rakesh Rivera, Vincent Tran, James Upton, and Carol Wu,
*Higher a-Numbers in `ℤ_p`-Towers via Counting Lattice Points*, INTEGERS 26 (2026), Article A78,
Proposition 6 (`integers-2026-A78-prop-6`). -/
public theorem deltaZeroSumCorrection_average_towerTau (p d : ℕ) [Fact p.Prime]
    (hd : d ∣ p - 1) :
    (∑ e ∈ Icc 1 (basePPeriod p (towerTau p d)⁻¹),
          deltaZeroSumCorrection p d (towerTau p d)⁻¹ e) / basePPeriod p (towerTau p d)⁻¹ -
        basePDigitAverage p (towerTau p d)⁻¹ / (2 * p) * (1 - 1 / (tauDen p d : ℚ)) = 0 := by
  have hp : p.Prime := Fact.out
  obtain ⟨hd0, hdlt, -, hT0⟩ := d_facts p d hd
  have hτ := towerTau_pos p d hd
  have hy : 0 < (towerTau p d)⁻¹ := inv_pos.mpr hτ
  have hD := basePDelay_towerTau_inv p d hd
  have hL := basePPeriod_towerTau_inv p d hd
  obtain ⟨hdig1, hdig2⟩ := basePDigit_towerTau_inv p d hd
  obtain ⟨hF1, hF2⟩ := deltaZeroSumCorrection_one_two p d hd
  set y := (towerTau p d)⁻¹ with hy_def
  set L := basePPeriod p y with hL_def
  set T := tauDen p d with hT_def
  set F := deltaZeroSumCorrection p d y with hF_def
  set c : ℚ := 1 / 2 * (1 - 1 / (p : ℚ)) * (1 - 1 / (T : ℚ)) with hc
  -- With `L = 1`, `F` and the digits repeat from the first index on.
  have hFper : L = 1 → F 2 = F 1 := by
    intro h1
    have h := (sum_higherANumberDelta_periodic p d hd hτ (primeToPDen_towerTau p d hd)).1 1
      (by rw [hD]; norm_num)
    rw [← hy_def, ← hL_def, h1] at h
    exact h
  have hdigper : L = 1 → basePDigit p y (-2) = basePDigit p y (-1) := by
    intro h1
    have h := (basePDigit_eventually_periodic_iff p hy 0 (L := 1) one_pos).mpr
      ⟨by rw [← hL_def, h1], by rw [hD]⟩ 1 (by norm_num)
    simpa using h
  -- Both averages are the means of the first two values.
  have havgF : (∑ e ∈ Icc 1 L, F e) / L = (F 1 + F 2) / 2 := by
    rcases hL with h | h
    · rw [h, hFper h]
      norm_num
    · rw [h, show Icc (1 : ℕ) 2 = {1, 2} by decide, sum_pair (by norm_num)]
      norm_num
  have havgdig : basePDigitAverage p y = ((d : ℚ) - 1 + ((p : ℚ) - d)) / 2 := by
    rw [basePDigitAverage, hD, ← hL_def]
    rcases hL with h | h
    · have h12 := hdigper h
      rw [hdig1, hdig2] at h12
      rw [h, show Icc ((0 : ℤ) + 1) (0 + ((1 : ℕ) : ℤ)) = {1} by decide, sum_singleton, hdig1]
      have h12Q : (p : ℚ) - d = d - 1 := by exact_mod_cast h12
      push_cast
      rw [h12Q]
      ring
    · rw [h, show Icc ((0 : ℤ) + 1) (0 + ((2 : ℕ) : ℤ)) = {1, 2} by decide,
        sum_pair (by norm_num), hdig1, hdig2]
      push_cast
      ring
  -- `F(1) + F(2) = c`, by the reflection and Proposition 2.
  have hTpQ : ((T * p : ℕ) : ℚ) ≠ 0 := by
    have : 0 < T * p := Nat.mul_pos hT0 hp.pos
    exact_mod_cast this.ne'
  have hsum2 : (∑ k ∈ Icc 1 (T * p), (higherANumberDeltaZero p d k : ℚ)) = (T * p : ℕ) * c := by
    have h := higherANumberDeltaZero_average p d hd
    rw [← hT_def, div_eq_iff (by exact_mod_cast hTpQ)] at h
    rw [h]
    push_cast
    ring
  have hTp : d ≤ T * p := by
    have : p ≤ T * p := Nat.le_mul_of_pos_left p hT0
    omega
  have hFsum : F 1 + F 2 = c := by
    rw [hF1, hF2, sum_sub_distrib, sum_sub_distrib]
    have hsplit := sum_deltaZero_split p d hd
    rw [← hT_def] at hsplit
    simp only [sum_const, Nat.card_Icc, nsmul_eq_mul, Nat.add_sub_cancel]
    have e1 : ((d - 1 : ℕ) : ℚ) = d - 1 := by rw [Nat.cast_sub hd0, Nat.cast_one]
    have e2 : ((T * p - d : ℕ) : ℚ) = T * p - d := by rw [Nat.cast_sub hTp, Nat.cast_mul]
    rw [e1, e2]
    have hsplit' := hsplit.trans hsum2
    push_cast at hsplit'
    linear_combination hsplit'
  rw [havgF, havgdig, hFsum, hc]
  have hpQ : (p : ℚ) ≠ 0 := by exact_mod_cast hp.ne_zero
  have hTQ : (T : ℚ) ≠ 0 := by exact_mod_cast hT0.ne'
  field_simp
  ring

open HigherANumbersTauAverage in
/-- **Sum of $\delta$ between the $\gamma$- and $\tau$-cutoffs, for every $r \ge 0$.** Let $p$ be
a prime, let $d$ be a divisor of $p - 1$ and let $r$ be a natural number. Write
$\tau = (p + 1)/d$, $\gamma = ((p - 1) r + (p + 1))/d$ and $\tau_D$ for the denominator of
$\tau$ in lowest terms; let $\delta$ be the rounding indicator, and for a rational $y$ let $L_y$
be the period, $D_y$ the delay and $\bar y$ the average repeating digit of the base-$p$
expansion of $y$, and let $F_y(e)$ be the $\delta_0$ correction sum of Lemma 9. Put
$D = D_{\gamma^{-1}}$, $L = L_{\gamma^{-1}}$, $s = \max(D + 1, 0)$ and
$\bar F = \frac{1}{L} \sum_{e=s}^{s+L-1} F_{\gamma^{-1}}(e)$. Then there is a function
$C : \mathbb{N} \to \mathbb{Q}$ such that $C(n + \operatorname{lcm}(L_{\tau^{-1}}, L)) = C(n)$
for every natural number $n \ge D$, and for every natural number $n \ge D$,
$$\sum_{\lfloor p^n/\gamma \rfloor < i \le \lfloor p^n/\tau \rfloor} \delta(i) =
\frac{1}{2} (\tau^{-1} - \gamma^{-1}) \left(1 - \frac{1}{\tau_D}\right) p^n +
\left(\frac{\overline{\gamma^{-1}}}{2p} \left(1 - \frac{1}{\tau_D}\right) - \bar F\right) n +
C(n).$$

Source: [Jeremy Booher, Jack Hsieh, Rakesh Rivera, Vincent Tran, James Upton, and Carol Wu,
*Higher a-Numbers in `ℤ_p`-Towers via Counting Lattice Points*
(Corollary 5)][booher2026higheranumbers], which states it for odd primes $p$ and integers
$r \ge 1$, with explicit periodic functions in place of $C$. -/
public theorem sum_higherANumberDelta_Ioc_towerGamma_towerTau (p d : ℕ) [Fact p.Prime]
    (hd : d ∣ p - 1) (r : ℕ) :
    ∃ C : ℕ → ℚ,
      (∀ n : ℕ, basePDelay p (towerGamma p d r)⁻¹ ≤ n →
        C (n + Nat.lcm (basePPeriod p (towerTau p d)⁻¹) (basePPeriod p (towerGamma p d r)⁻¹)) =
          C n) ∧
      ∀ n : ℕ, basePDelay p (towerGamma p d r)⁻¹ ≤ n →
        ∑ i ∈ Ioc ⌊(p : ℚ) ^ n / towerGamma p d r⌋₊ ⌊(p : ℚ) ^ n / towerTau p d⌋₊,
            (higherANumberDelta p d i : ℚ) =
          1 / 2 * ((towerTau p d)⁻¹ - (towerGamma p d r)⁻¹) * (1 - 1 / (tauDen p d : ℚ)) *
              (p : ℚ) ^ n +
            (basePDigitAverage p (towerGamma p d r)⁻¹ / (2 * p) * (1 - 1 / (tauDen p d : ℚ)) -
              (∑ e ∈ Ico (basePDelay p (towerGamma p d r)⁻¹ + 1).toNat
                    ((basePDelay p (towerGamma p d r)⁻¹ + 1).toNat +
                      basePPeriod p (towerGamma p d r)⁻¹),
                  deltaZeroSumCorrection p d (towerGamma p d r)⁻¹ e) /
                basePPeriod p (towerGamma p d r)⁻¹) * n +
            C n := by
  have hp : p.Prime := Fact.out
  have hτ := towerTau_pos p d hd
  have htprime := primeToPDen_towerTau p d hd
  have hDτ := basePDelay_towerTau_inv p d hd
  have h6 := deltaZeroSumCorrection_average_towerTau p d hd
  have hdpos : 0 < d := (d_facts p d hd).1
  obtain ⟨k, hk⟩ := hd
  have hkQ : (p : ℚ) - 1 = d * k := by
    rw [← Nat.cast_one, ← Nat.cast_sub hp.one_le]
    exact_mod_cast hk
  have hgamma : towerGamma p d r = towerTau p d + ((k * r : ℕ) : ℚ) := by
    have hdQ : (d : ℚ) ≠ 0 := by exact_mod_cast hdpos.ne'
    rw [towerGamma, towerTau, hkQ, Nat.cast_mul]
    field_simp
    ring
  have hle : towerTau p d ≤ towerGamma p d r := by
    rw [hgamma]
    exact le_add_of_nonneg_right (Nat.cast_nonneg _)
  have hγ : 0 < towerGamma p d r := hτ.trans_le hle
  have hgprime : primeToPDen p (towerGamma p d r) = tauDen p d := by
    rw [← htprime]
    simp only [primeToPDen, hgamma, Rat.add_natCast_den]
  obtain ⟨-, Bτ, hBτ, hSτ⟩ := sum_higherANumberDelta_periodic p d ⟨k, hk⟩ hτ htprime
  obtain ⟨-, Bγ, hBγ, hSγ⟩ := sum_higherANumberDelta_periodic p d ⟨k, hk⟩ hγ hgprime
  refine ⟨fun n => Bτ n - Bγ n, ?_, ?_⟩
  · intro n hn
    have hτper (j : ℕ) : Bτ (n + basePPeriod p (towerTau p d)⁻¹ * j) = Bτ n := by
      induction j with
      | zero => simp
      | succ j ih =>
        rw [Nat.mul_succ, ← add_assoc, hBτ _ (by rw [hDτ]; positivity), ih]
    have hγper (j : ℕ) : Bγ (n + basePPeriod p (towerGamma p d r)⁻¹ * j) = Bγ n := by
      induction j with
      | zero => simp
      | succ j ih =>
        rw [Nat.mul_succ, ← add_assoc,
          hBγ _ (hn.trans (by exact_mod_cast Nat.le_add_right n _)), ih]
    obtain ⟨a, ha⟩ := Nat.dvd_lcm_left (basePPeriod p (towerTau p d)⁻¹)
      (basePPeriod p (towerGamma p d r)⁻¹)
    obtain ⟨b, hb⟩ := Nat.dvd_lcm_right (basePPeriod p (towerTau p d)⁻¹)
      (basePPeriod p (towerGamma p d r)⁻¹)
    change Bτ (n + _) - Bγ (n + _) = Bτ n - Bγ n
    rw [congrArg (fun m => Bτ (n + m)) ha, hτper, congrArg (fun m => Bγ (n + m)) hb, hγper]
  · intro n hn
    have hfloor : ⌊(p : ℚ) ^ n / towerGamma p d r⌋₊ ≤ ⌊(p : ℚ) ^ n / towerTau p d⌋₊ :=
      Nat.floor_le_floor (div_le_div_of_nonneg_left (by positivity) hτ hle)
    have hsum : ∑ i ∈ Ioc ⌊(p : ℚ) ^ n / towerGamma p d r⌋₊ ⌊(p : ℚ) ^ n / towerTau p d⌋₊,
          (higherANumberDelta p d i : ℚ) =
        ∑ i ∈ Icc 1 ⌊(p : ℚ) ^ n / towerTau p d⌋₊, (higherANumberDelta p d i : ℚ) -
          ∑ i ∈ Icc 1 ⌊(p : ℚ) ^ n / towerGamma p d r⌋₊, (higherANumberDelta p d i : ℚ) := by
      have hI (m : ℕ) : Icc 1 m = Ioc 0 m := by simpa using Icc_add_one_left_eq_Ioc 0 m
      rw [hI, hI, eq_sub_iff_add_eq, add_comm]
      exact sum_Ioc_consecutive _ (Nat.zero_le _) hfloor
    have hIco : Ico (basePDelay p (towerTau p d)⁻¹ + 1).toNat
        ((basePDelay p (towerTau p d)⁻¹ + 1).toNat + basePPeriod p (towerTau p d)⁻¹) =
        Icc 1 (basePPeriod p (towerTau p d)⁻¹) := by
      rw [hDτ]
      ext m
      simp only [zero_add, Int.toNat_one, mem_Ico, mem_Icc]
      omega
    rw [hsum, hSτ n (by rw [hDτ]; positivity), hSγ n hn, hIco]
    change _ = _ + _ * n + (Bτ n - Bγ n)
    linear_combination (n : ℚ) * h6

-- The source states Corollary 5 for `r ≥ 1`, but the proof does not use `0 < r`: this is
-- `sum_higherANumberDelta_Ioc_towerGamma_towerTau`, which holds for every natural number `r`.
set_option linter.unusedVariables false in
/-- **Sum of $\delta$ between the $\gamma$- and $\tau$-cutoffs.** Let $p$ be a prime, let $d$
be a divisor of $p - 1$ and let $r \ge 1$ be an integer. Write $\tau = (p + 1)/d$,
$\gamma = ((p - 1) r + (p + 1))/d$ and $\tau_D$ for the denominator of $\tau$ in lowest terms;
let $\delta$ be the rounding indicator, and for a rational $y$ let $L_y$ be the period, $D_y$
the delay and $\bar y$ the average repeating digit of the base-$p$ expansion of $y$, and let
$F_y(e)$ be the $\delta_0$ correction sum of Lemma 9. Put $D = D_{\gamma^{-1}}$,
$L = L_{\gamma^{-1}}$, $s = \max(D + 1, 0)$ and
$\bar F = \frac{1}{L} \sum_{e=s}^{s+L-1} F_{\gamma^{-1}}(e)$. Then there is a function
$C : \mathbb{N} \to \mathbb{Q}$ such that $C(n + \operatorname{lcm}(L_{\tau^{-1}}, L)) = C(n)$
for every natural number $n \ge D$, and for every natural number $n \ge D$,
$$\sum_{\lfloor p^n/\gamma \rfloor < i \le \lfloor p^n/\tau \rfloor} \delta(i) =
\frac{1}{2} (\tau^{-1} - \gamma^{-1}) \left(1 - \frac{1}{\tau_D}\right) p^n +
\left(\frac{\overline{\gamma^{-1}}}{2p} \left(1 - \frac{1}{\tau_D}\right) - \bar F\right) n +
C(n).$$

The paper's explicit $B$ functions are replaced by the existential $C$.

Source: Jeremy Booher, Jack Hsieh, Rakesh Rivera, Vincent Tran, James Upton, and Carol Wu,
*Higher a-Numbers in `ℤ_p`-Towers via Counting Lattice Points*, INTEGERS 26 (2026), Article A78,
Corollary 5 (`integers-2026-A78-cor-5`). -/
@[nolint unusedArguments]
public theorem sum_higherANumberDelta_difference (p d : ℕ) [Fact p.Prime] (hd : d ∣ p - 1)
    (r : ℕ) (hr : 0 < r) :
    ∃ C : ℕ → ℚ,
      (∀ n : ℕ, basePDelay p (towerGamma p d r)⁻¹ ≤ n →
        C (n + Nat.lcm (basePPeriod p (towerTau p d)⁻¹) (basePPeriod p (towerGamma p d r)⁻¹)) =
          C n) ∧
      ∀ n : ℕ, basePDelay p (towerGamma p d r)⁻¹ ≤ n →
        ∑ i ∈ Ioc ⌊(p : ℚ) ^ n / towerGamma p d r⌋₊ ⌊(p : ℚ) ^ n / towerTau p d⌋₊,
            (higherANumberDelta p d i : ℚ) =
          1 / 2 * ((towerTau p d)⁻¹ - (towerGamma p d r)⁻¹) * (1 - 1 / (tauDen p d : ℚ)) *
              (p : ℚ) ^ n +
            (basePDigitAverage p (towerGamma p d r)⁻¹ / (2 * p) * (1 - 1 / (tauDen p d : ℚ)) -
              (∑ e ∈ Ico (basePDelay p (towerGamma p d r)⁻¹ + 1).toNat
                    ((basePDelay p (towerGamma p d r)⁻¹ + 1).toNat +
                      basePPeriod p (towerGamma p d r)⁻¹),
                  deltaZeroSumCorrection p d (towerGamma p d r)⁻¹ e) /
                basePPeriod p (towerGamma p d r)⁻¹) * n +
            C n :=
  sum_higherANumberDelta_Ioc_towerGamma_towerTau p d hd r

end MetaMathlibExt
