/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.NumberTheory.HigherANumbersLatticeCountSums
public import MathlibExt.NumberTheory.HigherANumbersPeriodicSumFloorMulPowModEq
import Mathlib.Data.Rat.Lemmas
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import MathlibExt.NumberTheory.HigherANumbersBasePDigitPeriod


/-!
# Floor sums and their difference for the tower ratios

`floorSumCorrection` defines the periodic correction for sums of floors.
`sum_pow_sub_floor` evaluates the sum of `p ^ n - ⌊x i⌋` over `1 ≤ i ≤ ⌊p ^ n / x⌋` for a prime
`p` and a positive rational `x` with `v_p(x) ≥ 0`, by decomposing the fractional-part sum into
complete denominator periods and a remainder. It also shows that the correction is periodic in
`n ≥ D_{x⁻¹}` with period `L_{x⁻¹}`: the fractional parts of `x⁻¹ p ^ n` are periodic there
(`fract_mul_pow_periodic`), and so are the floors `⌊x⁻¹ p ^ n⌋` modulo the prime-to-`p` part
of the denominator of `x` (`floor_mul_pow_modEq`). `sum_floor_difference` computes the
difference of two such sums for `towerTau` and `towerGamma`.

## References

* [Jeremy Booher, Jack Hsieh, Rakesh Rivera, Vincent Tran, James Upton, and Carol Wu,
  *Higher a-Numbers in `ℤ_p`-Towers via Counting Lattice Points* (Proposition 4 and
  Corollary 3)][booher2026higheranumbers]
-/

open Finset

namespace MetaMathlibExt

@[expose] public section

/-- **The correction term $A_{x^{-1}}$ for sums of floors.** For a natural number $p$, a rational
$x$ and a natural number $n$, let $x_D$ be the prime-to-$p$ part of the denominator of $x$, write
$\lbrace t \rbrace = t - \lfloor t \rfloor$ for the fractional part of $t$, and put
$y = x^{-1} p^n$ (with $y = 0$ when $x = 0$). Define
$$A_{x^{-1}}(n) = \frac12 \left(-\left(1 - \frac1{x_D}\right) + x (1 - \lbrace y \rbrace)\right)
\lbrace y \rbrace + \sum_{k=1}^{\lfloor y \rfloor \bmod x_D}
\left(\lbrace x k \rbrace - \frac12 \left(1 - \frac1{x_D}\right)\right),$$
where $\lfloor y \rfloor$ is read as $0$ when $y < 0$.

This is the periodic correction term of Proposition 4.

Source: Booher, Hsieh, Rivera, Tran, Upton, and Wu, *Higher a-Numbers in `ℤ_p`-Towers via
Counting Lattice Points*, INTEGERS 26 (2026), Article A78,
Proposition 4 (`A_{x^{-1}}`). -/
noncomputable def floorSumCorrection (p : ℕ) (x : ℚ) (n : ℕ) : ℚ :=
  1 / 2 * (-(1 - 1 / (primeToPDen p x : ℚ)) + x * (1 - Int.fract ((p : ℚ) ^ n / x))) *
      Int.fract ((p : ℚ) ^ n / x) +
    ∑ k ∈ Icc 1 (⌊(p : ℚ) ^ n / x⌋₊ % primeToPDen p x),
      (Int.fract (x * k) - 1 / 2 * (1 - 1 / (primeToPDen p x : ℚ)))

private lemma fract_mul_ne_zero (x : ℚ) (i : ℕ) (hi : 0 < i) (hlt : i < x.den) :
    Int.fract (x * i) ≠ 0 := by
  intro h
  obtain ⟨z, hz⟩ := Int.fract_eq_zero_iff.mp h
  have heq : (x.num : ℚ) * i = (z : ℚ) * x.den := by
    calc
      (x.num : ℚ) * i = (x * i) * x.den := by rw [← Rat.mul_den_eq_num]; ring
      _ = (z : ℚ) * x.den := by rw [← hz]
  have hdiv : (x.den : ℤ) ∣ x.num * i := by
    refine ⟨z, ?_⟩
    exact_mod_cast heq.trans (mul_comm _ _)
  have hnat : x.den ∣ x.num.natAbs * i := by
    simpa [Int.natAbs_mul] using (Int.natAbs_dvd_natAbs.mpr hdiv)
  exact Nat.not_dvd_of_pos_of_lt hi hlt (x.reduced.symm.dvd_of_dvd_mul_left hnat)

private lemma sum_fract_period (x : ℚ) :
    (∑ i ∈ Icc 1 x.den, Int.fract (x * i)) / x.den =
      1 / 2 * (1 - 1 / (x.den : ℚ)) := by
  have hpos := Rat.den_pos x
  have hne : (x.den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hpos.ne'
  have href (i : ℕ) (hi : i ∈ Ico 1 x.den) :
      Int.fract (x * i) + Int.fract (x * (x.den - i : ℕ)) = 1 := by
    obtain ⟨hi, hlt⟩ := mem_Ico.mp hi
    have heq : x * (x.den - i : ℕ) = - (x * i) + (x.num : ℚ) := by
      rw [Nat.cast_sub hlt.le, mul_sub, Rat.mul_den_eq_num]
      ring
    rw [heq, Int.fract_add_intCast, Int.fract_neg (fract_mul_ne_zero x i hi hlt)]
    ring
  have hs : (∑ i ∈ Ico 1 x.den, Int.fract (x * (x.den - i : ℕ))) =
      ∑ i ∈ Ico 1 x.den, Int.fract (x * i) := by
    simpa using sum_Ico_reflect (fun i : ℕ ↦ Int.fract (x * i)) 1
      (n := x.den) (m := x.den) (Nat.le_succ _)
  have hsum : 2 * (∑ i ∈ Ico 1 x.den, Int.fract (x * i)) = (x.den : ℚ) - 1 := by
    have hh := sum_congr rfl href
    rw [sum_add_distrib, hs] at hh
    simpa [nsmul_eq_mul, Nat.cast_sub hpos, two_mul] using hh
  have htop : (∑ i ∈ Icc 1 x.den, Int.fract (x * i)) =
      ∑ i ∈ Ico 1 x.den, Int.fract (x * i) := by
    rw [← Ico_add_one_right_eq_Icc, sum_Ico_succ_top hpos]
    simp [Rat.mul_den_eq_num]
  rw [htop]
  field_simp
  nlinarith [hsum]

private lemma sum_fract (x : ℚ) (N : ℕ) :
    ∑ i ∈ Icc 1 N, Int.fract (x * i) =
      N * (1 / 2 * (1 - 1 / (x.den : ℚ))) +
        ∑ i ∈ Icc 1 (N % x.den),
          (Int.fract (x * i) - 1 / 2 * (1 - 1 / (x.den : ℚ))) := by
  have hper (i : ℕ) (_hi : 1 ≤ i) :
      Int.fract (x * (i + x.den : ℕ)) = Int.fract (x * i) := by
    rw [Nat.cast_add, mul_add, Rat.mul_den_eq_num, Int.fract_add_intCast]
  simpa only [sum_fract_period] using
    sum_Icc_of_periodic (fun i : ℕ ↦ Int.fract (x * i)) (Rat.den_pos x) hper N

private lemma floor_sum_core (x : ℚ) (hx : 0 < x) (M : ℕ) :
    ∑ i ∈ Icc 1 ⌊(M : ℚ) / x⌋₊, ((M : ℚ) - ⌊x * i⌋) =
      1 / 2 * x⁻¹ * (M : ℚ) ^ 2 +
        1 / 2 * (x⁻¹ * (1 - 1 / (x.den : ℚ)) - 1) * M +
        1 / 2 * (-(1 - 1 / (x.den : ℚ)) + x * (1 - Int.fract ((M : ℚ) / x))) *
          Int.fract ((M : ℚ) / x) +
        ∑ i ∈ Icc 1 (⌊(M : ℚ) / x⌋₊ % x.den),
          (Int.fract (x * i) - 1 / 2 * (1 - 1 / (x.den : ℚ))) := by
  let N := ⌊(M : ℚ) / x⌋₊
  have hN : (N : ℚ) = (M : ℚ) / x - Int.fract ((M : ℚ) / x) := by
    dsimp only [N]
    rw [natCast_floor_eq_intCast_floor (div_nonneg (Nat.cast_nonneg M) hx.le), Int.self_sub_fract]
  have hsumId : (∑ i ∈ Icc 1 N, (i : ℚ)) = (N : ℚ) * (N + 1) / 2 := by
    have hrange : (∑ i ∈ range (N + 1), (i : ℚ)) = ∑ i ∈ Icc 1 N, (i : ℚ) := by
      have hh := sum_Ico_consecutive (fun i : ℕ ↦ (i : ℚ)) (show 0 ≤ 1 by decide)
        (show 1 ≤ N + 1 by omega)
      rw [Nat.Ico_zero_eq_range, Nat.Ico_zero_eq_range, Ico_add_one_right_eq_Icc] at hh
      simpa using hh.symm
    have hh : (∑ i ∈ range (N + 1), i) * 2 = (N + 1) * N := by
      simpa using sum_range_id_mul_two (N + 1)
    have hhQ := congrArg (fun m : ℕ ↦ (m : ℚ)) hh
    push_cast at hhQ
    rw [hrange] at hhQ
    linarith
  have hs := sum_fract x N
  have hdecomp : (∑ i ∈ Icc 1 N, ((M : ℚ) - ⌊x * i⌋)) =
      (N : ℚ) * M - x * ((N : ℚ) * (N + 1) / 2) +
        ∑ i ∈ Icc 1 N, Int.fract (x * i) := by
    simp_rw [← Int.self_sub_fract]
    rw [sum_sub_distrib, sum_sub_distrib, ← mul_sum, hsumId]
    simp only [sum_const, Nat.card_Icc, Nat.add_sub_cancel, nsmul_eq_mul]
    ring
  change (∑ i ∈ Icc 1 N, ((M : ℚ) - ⌊x * i⌋)) = _
  rw [hdecomp, hs]
  dsimp only [N] at hN ⊢
  rw [hN]
  field_simp
  ring

private lemma floor_sum_pow (p : ℕ) (x : ℚ) (hx : 0 < x)
    (hden : primeToPDen p x = x.den) (n : ℕ) :
    ∑ i ∈ Icc 1 ⌊(p : ℚ) ^ n / x⌋₊, ((p : ℚ) ^ n - ⌊x * i⌋) =
      1 / 2 * x⁻¹ * (p : ℚ) ^ (2 * n) +
        1 / 2 * (x⁻¹ * (1 - 1 / (x.den : ℚ)) - 1) * (p : ℚ) ^ n +
        floorSumCorrection p x n := by
  simpa only [floorSumCorrection, hden, Nat.cast_pow, ← pow_mul, mul_comm n 2, add_assoc] using
    floor_sum_core x hx (p ^ n)

-- Under `v_p(x) ≥ 0` the prime `p` does not divide the denominator of `x`, so the prime-to-`p`
-- part of the denominator is the whole denominator.
private lemma primeToPDen_eq_den (p : ℕ) [Fact p.Prime] {x : ℚ} (hv : 0 ≤ padicValRat p x) :
    primeToPDen p x = x.den := by
  have hp : p.Prime := Fact.out
  have hnot : ¬ p ∣ x.den := by
    intro hdvd
    have hnum : ¬ p ∣ x.num.natAbs := fun h =>
      hp.one_lt.ne' (Nat.eq_one_of_dvd_coprimes x.reduced h hdvd)
    have h1 := one_le_multiplicity_of_dvd x.den_nz hdvd
    rw [padicValRat_def, padicValInt, multiplicity_eq_zero_of_not_dvd hnum] at hv
    omega
  simp only [primeToPDen, Nat.padicValNat_def, multiplicity_eq_zero_of_not_dvd hnot, pow_zero,
    Nat.div_one]

/-- **Sum of $p^n - \lfloor x i \rfloor$.** Let $p$ be a prime and $x$ a positive rational with
$v_p(x) \ge 0$. Let $x_D$ be the prime-to-$p$ part of the denominator of $x$, let $D_{x^{-1}}$
and $L_{x^{-1}}$ be the delay and the period of the base-$p$ expansion of $x^{-1}$, and let
$A_{x^{-1}}(n)$ be the periodic correction of Proposition 4. Then for every natural number $n$,
$$\sum_{i=1}^{\lfloor p^n/x \rfloor} \left(p^n - \lfloor x i \rfloor\right) =
\frac{1}{2} x^{-1} p^{2n} +
\frac{1}{2} \left(x^{-1} \left(1 - \frac{1}{x_D}\right) - 1\right) p^n + A_{x^{-1}}(n),$$
and $A_{x^{-1}}(n + L_{x^{-1}}) = A_{x^{-1}}(n)$ for every natural number $n \ge D_{x^{-1}}$.

Source: Jeremy Booher, Jack Hsieh, Rakesh Rivera, Vincent Tran, James Upton, and Carol Wu,
*Higher a-Numbers in `ℤ_p`-Towers via Counting Lattice Points*, INTEGERS 26 (2026), Article A78,
Proposition 4 (`integers-2026-A78-prop-4`). -/
public theorem sum_pow_sub_floor (p : ℕ) [Fact p.Prime] {x : ℚ} (hx : 0 < x)
    (hv : 0 ≤ padicValRat p x) :
    (∀ n : ℕ, ∑ i ∈ Icc 1 ⌊(p : ℚ) ^ n / x⌋₊, ((p : ℚ) ^ n - ⌊x * i⌋) =
        1 / 2 * x⁻¹ * (p : ℚ) ^ (2 * n) +
          1 / 2 * (x⁻¹ * (1 - 1 / (primeToPDen p x : ℚ)) - 1) * (p : ℚ) ^ n +
          floorSumCorrection p x n) ∧
      ∀ n : ℕ, basePDelay p x⁻¹ ≤ n →
        floorSumCorrection p x (n + basePPeriod p x⁻¹) = floorSumCorrection p x n := by
  have hden := primeToPDen_eq_den p hv
  refine ⟨fun n => by rw [hden]; exact floor_sum_pow p x hx hden n, fun n hn => ?_⟩
  have hy : 0 < x⁻¹ := inv_pos.mpr hx
  have hq (m : ℕ) : x⁻¹ * (p : ℚ) ^ (m : ℤ) = (p : ℚ) ^ m / x := by
    rw [zpow_natCast, div_eq_inv_mul]
  have hfract : Int.fract ((p : ℚ) ^ (n + basePPeriod p x⁻¹) / x) =
      Int.fract ((p : ℚ) ^ n / x) := by
    have h := (fract_mul_pow_periodic p hy).1 n hn
    rwa [← Nat.cast_add, hq, hq] at h
  have hnum : primeToPNum p x⁻¹ = primeToPDen p x := by
    have h : x⁻¹.num.natAbs = x.den := by
      rw [Rat.num_inv, Int.sign_eq_one_of_pos (Rat.num_pos.mpr hx), one_mul, Int.natAbs_natCast]
    rw [primeToPNum, h]
    rfl
  have hmod : ⌊(p : ℚ) ^ (n + basePPeriod p x⁻¹) / x⌋₊ % primeToPDen p x =
      ⌊(p : ℚ) ^ n / x⌋₊ % primeToPDen p x := by
    have h := (floor_mul_pow_modEq p hy).1 n hn
    rw [hnum, ← Nat.cast_add, hq, hq,
      ← Int.natCast_floor_eq_floor (div_nonneg (by positivity) hx.le),
      ← Int.natCast_floor_eq_floor (div_nonneg (by positivity) hx.le)] at h
    exact (Int.natCast_modEq_iff.mp h).symm
  simp only [floorSumCorrection, hfract, hmod]

/-- **Difference of the floor sums for $\tau$ and $\gamma$.** Let $p$ be a prime, $d$ a natural
number dividing $p - 1$, and $r$ and $n$ natural numbers. Put $\tau = (p + 1)/d$ and
$\gamma = ((p - 1) r + (p + 1))/d$, let $\tau_D$ be the denominator of $\tau$ in lowest terms,
and for a rational $x$ let $A_{x^{-1}}(n)$ be the periodic correction of Proposition 4. Then
$$
\sum_{i=1}^{\lfloor \tau^{-1} p^n \rfloor} (p^n - \lfloor \tau i \rfloor) -
\sum_{i=1}^{\lfloor \gamma^{-1} p^n \rfloor} (p^n - \lfloor \gamma i \rfloor) =
\tfrac12 (\tau^{-1} - \gamma^{-1}) p^{2n} +
\tfrac12 (\tau^{-1} - \gamma^{-1})(1 - 1/\tau_D) p^n + (A_{\tau^{-1}}(n) - A_{\gamma^{-1}}(n)).
$$

Source: Jeremy Booher, Jack Hsieh, Rakesh Rivera, Vincent Tran, James Upton, and Carol Wu,
*Higher a-Numbers in `ℤ_p`-Towers via Counting Lattice Points*, INTEGERS 26 (2026), Article A78,
Corollary 3 (`integers-2026-A78-cor-3`). -/
public theorem sum_floor_difference (p d : ℕ) [Fact p.Prime] (hd : d ∣ p - 1) (r n : ℕ) :
    ∑ i ∈ Icc 1 ⌊(p : ℚ) ^ n / towerTau p d⌋₊, ((p : ℚ) ^ n - ⌊towerTau p d * i⌋) -
        ∑ i ∈ Icc 1 ⌊(p : ℚ) ^ n / towerGamma p d r⌋₊, ((p : ℚ) ^ n - ⌊towerGamma p d r * i⌋) =
      1 / 2 * ((towerTau p d)⁻¹ - (towerGamma p d r)⁻¹) * (p : ℚ) ^ (2 * n) +
        1 / 2 * ((towerTau p d)⁻¹ - (towerGamma p d r)⁻¹) * (1 - 1 / (tauDen p d : ℚ)) *
          (p : ℚ) ^ n +
        (floorSumCorrection p (towerTau p d) n - floorSumCorrection p (towerGamma p d r) n)
    := by
  have hp : p.Prime := Fact.out
  have hp1 := hp.one_lt
  have hdpos : 0 < d := Nat.pos_of_dvd_of_pos hd (by omega : 0 < p - 1)
  have hdQ : (0 : ℚ) < d := by exact_mod_cast hdpos
  have htpos : 0 < towerTau p d := by
    unfold towerTau
    exact div_pos (by positivity) hdQ
  have htden : (towerTau p d).den ∣ d := by
    have hh : ((towerTau p d).den : ℤ) ∣ (d : ℤ) := by
      simpa [Rat.divInt_eq_div, towerTau] using Rat.den_dvd ((p : ℤ) + 1) (d : ℤ)
    exact Int.natCast_dvd_natCast.mp hh
  have hnot : ¬ p ∣ (towerTau p d).den := by
    intro hh
    exact Nat.not_dvd_of_pos_of_lt (by omega : 0 < p - 1)
      (by omega : p - 1 < p) (hh.trans (htden.trans hd))
  have htprime : primeToPDen p (towerTau p d) = (towerTau p d).den := by
    simp only [primeToPDen, Nat.padicValNat_def, multiplicity_eq_zero_of_not_dvd hnot,
      pow_zero, Nat.div_one]
  obtain ⟨k, hk⟩ := hd
  have hkQ : (p : ℚ) - 1 = d * k := by
    rw [← Nat.cast_one, ← Nat.cast_sub hp.one_le]
    exact_mod_cast hk
  have hgamma : towerGamma p d r = towerTau p d + ((k * r : ℕ) : ℚ) := by
    rw [towerGamma, towerTau, hkQ, Nat.cast_mul]
    field_simp
    ring
  have hgpos : 0 < towerGamma p d r := by
    rw [hgamma]
    exact add_pos_of_pos_of_nonneg htpos (Nat.cast_nonneg _)
  have hgden : (towerGamma p d r).den = (towerTau p d).den := by
    rw [hgamma, Rat.add_natCast_den]
  have hgprime : primeToPDen p (towerGamma p d r) = (towerGamma p d r).den := by
    simpa only [primeToPDen, hgden] using htprime
  rw [floor_sum_pow p _ htpos htprime n, floor_sum_pow p _ hgpos hgprime n, hgden, tauDen]
  ring

end
end MetaMathlibExt
