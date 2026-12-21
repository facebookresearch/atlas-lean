/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.NumberTheory.HigherANumbersPeriodicSum
public import Mathlib.Algebra.BigOperators.Intervals
public import Mathlib.Algebra.Field.Basic
public import Mathlib.Algebra.Order.Floor.Ring
public import Mathlib.Data.Int.Interval
public import Mathlib.Data.Rat.Floor
public import Mathlib.Data.ZMod.Basic
public import Mathlib.GroupTheory.OrderOfElement
public import Mathlib.NumberTheory.Padics.PadicVal.Basic
public import MathlibExt.NumberTheory.HigherANumbersPeriodicSumFloorMulPowModEq
public import MathlibExt.NumberTheory.HigherANumbersTowerTauAdjacentDigits
public import MathlibExt.NumberTheory.HigherANumbersDeltaDigitCriterion
public import MathlibExt.NumberTheory.HigherANumbersLatticeCountSums
public import MathlibExt.NumberTheory.HigherANumbersBasePDigitPeriod
public import MathlibExt.NumberTheory.HigherANumbersPeriodicSumHigherANumberLatticeCountPeriodSmallD
public import MathlibExt.NumberTheory.HigherANumbersPeriodicSumSumHigherANumberDeltaByExponent
public import MathlibExt.NumberTheory.HigherANumbersPeriodicSumSumHigherANumberDeltaEq
public import MathlibExt.NumberTheory.HigherANumbersPeriodicSumSumFloorDifference

import Mathlib.Algebra.Ring.GeomSum
import Mathlib.Data.Rat.Lemmas
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Asymptotic formula for higher `a`-numbers

We prove `MetaMathlibExt.higherANumberLatticeCount_asymptotic`: for a prime `p`, a divisor `d`
of `p - 1` and `r ≥ 1`, the lattice-point count `A_r(n)` equals
`r / (r + (p + 1)/(p - 1)) · d/(2(p + 1)) · p^(2n) + λ_r n + ν_r(n)` for all large `n`, where
`ν_r` is eventually periodic with period `lcm(2, ord_{D_r} p)`.

The proof combines the expression of `A_r(n)` as floor sums and sums of `δ` (Proposition 3)
with the evaluation of the floor sums (Corollary 3) and of the `δ` sums (Corollary 4). The
`p^n` terms cancel. The remaining correction terms depend on `n` only through fractional parts
of `x p^n` and residues of `⌊x p^n⌋` modulo `τ_D p`, for `x = τ⁻¹, γ⁻¹`, and these are
eventually periodic in `n`. Partial sums of an eventually periodic sequence are a linear term
plus an eventually periodic term.

## References

* Jeremy Booher, Jack Hsieh, Rakesh Rivera, Vincent Tran, James Upton, and Carol Wu,
  *Higher a-Numbers in `ℤ_p`-Towers via Counting Lattice Points*, INTEGERS 26 (2026),
  Article A78, Theorem 2.
-/

open Finset

namespace MetaMathlibExt

section Helpers

/- Shifting `n` by a multiple of the period adds an integral multiple of `x_N p` to `x p^n`. -/
private lemma mul_pow_add_eq (p : ℕ) [Fact p.Prime] {x : ℚ} (hx : 0 < x) {M : ℕ}
    (hM : primeToPDen p x ∣ p ^ M - 1) {j : ℕ} (hj : padicValNat p x.den < j) :
    ∃ K : ℕ, x * (p : ℚ) ^ (j + M) = x * (p : ℚ) ^ j + ((x.num.natAbs * p * K : ℕ) : ℚ) := by
  have hp : p.Prime := Fact.out
  set v := padicValNat p x.den with hv
  obtain ⟨t, ht⟩ := hM
  obtain ⟨i, rfl⟩ : ∃ i, j = v + 1 + i := ⟨j - (v + 1), by omega⟩
  refine ⟨p ^ i * t, ?_⟩
  have hden : primeToPDen p x * p ^ v = x.den := Nat.div_mul_cancel (by
    simpa only [Nat.padicValNat_def] using pow_multiplicity_dvd p x.den)
  have hdenQ : (x.den : ℚ) = primeToPDen p x * (p : ℚ) ^ v := by
    exact_mod_cast hden.symm
  have hpM : (p : ℚ) ^ M = primeToPDen p x * t + 1 := by
    have h1 : 1 ≤ p ^ M := Nat.one_le_pow _ _ hp.pos
    have h2 : p ^ M = primeToPDen p x * t + 1 := by omega
    exact_mod_cast h2
  have hnum : ((x.num.natAbs : ℕ) : ℚ) = x.num := by
    rw [← Int.cast_natCast, Int.natAbs_of_nonneg (Rat.num_pos.mpr hx).le]
  have e : (x.num : ℚ) = x * (primeToPDen p x * (p : ℚ) ^ v) := by
    rw [← hdenQ, Rat.mul_den_eq_num]
  push_cast
  rw [hnum, e, pow_add _ (v + 1 + i) M, hpM]
  ring

private lemma fract_mul_pow_add (p : ℕ) [Fact p.Prime] {x : ℚ} (hx : 0 < x) {M : ℕ}
    (hM : primeToPDen p x ∣ p ^ M - 1) {j : ℕ} (hj : padicValNat p x.den < j) :
    Int.fract (x * (p : ℚ) ^ (j + M)) = Int.fract (x * (p : ℚ) ^ j) := by
  obtain ⟨K, hK⟩ := mul_pow_add_eq p hx hM hj
  rw [hK, Int.fract_add_natCast]

private lemma floor_mul_pow_add_mod (p : ℕ) [Fact p.Prime] {x : ℚ} (hx : 0 < x) {M : ℕ}
    (hM : primeToPDen p x ∣ p ^ M - 1) {j : ℕ} (hj : padicValNat p x.den < j) {m : ℕ}
    (hm : m ∣ x.num.natAbs * p) :
    ⌊x * (p : ℚ) ^ (j + M)⌋₊ % m = ⌊x * (p : ℚ) ^ j⌋₊ % m := by
  obtain ⟨K, hK⟩ := mul_pow_add_eq p hx hM hj
  rw [hK, Nat.floor_add_natCast (by positivity)]
  obtain ⟨c, hc⟩ := hm
  rw [hc, mul_assoc, Nat.add_mul_mod_self_left]

private lemma inv_num_natAbs {y : ℚ} (hy : 0 < y) : (y⁻¹).num.natAbs = y.den := by
  simp [Rat.num_inv, Int.sign_eq_one_of_pos (Rat.num_pos.mpr hy)]

private lemma primeToPDen_dvd_den (p : ℕ) (x : ℚ) : primeToPDen p x ∣ x.den :=
  Nat.div_dvd_of_dvd (by simpa only [Nat.padicValNat_def] using pow_multiplicity_dvd p x.den)

private lemma dvd_pow_sub_one_of_dvd {p G a M : ℕ} (h : G ∣ p ^ a - 1) (ha : a ∣ M) :
    G ∣ p ^ M - 1 := by
  obtain ⟨b, rfl⟩ := ha
  exact h.trans (by rw [pow_mul]; exact Nat.sub_one_dvd_pow_sub_one _ _)

private lemma dvd_pow_sub_one_of_orderOf_dvd {p G M : ℕ} (hp : 1 ≤ p)
    (h : orderOf (p : ZMod G) ∣ M) : G ∣ p ^ M - 1 := by
  have h1 : ((p : ZMod G)) ^ M = 1 := orderOf_dvd_iff_pow_eq_one.mp h
  rw [← ZMod.natCast_eq_zero_iff, Nat.cast_sub (Nat.one_le_pow _ _ hp), Nat.cast_pow, h1,
    Nat.cast_one, sub_self]

/- The window sums of an eventually periodic sequence are eventually constant. -/
private lemma window_sum_const (g : ℕ → ℚ) {M N0 : ℕ} (hg : ∀ e, N0 ≤ e → g (e + M) = g e)
    (m : ℕ) (hm : N0 ≤ m) :
    ∑ i ∈ range M, g (m + i) = ∑ i ∈ range M, g (N0 + i) := by
  induction m, hm using Nat.le_induction with
  | base => rfl
  | succ m hm ih =>
    rw [← ih]
    cases M with
    | zero => simp
    | succ M =>
      have hgm : g (m + 1 + M) = g (m + 0) := by
        rw [show m + 1 + M = m + (M + 1) by omega, add_zero]
        exact hg m hm
      rw [sum_range_succ, sum_range_succ' (fun i => g (m + i)), hgm]
      congr 1
      exact sum_congr rfl fun i _ => by rw [show m + 1 + i = m + (i + 1) by omega]

/- Partial sums of an eventually periodic sequence grow linearly along the period. -/
private lemma partial_sum_shift (g : ℕ → ℚ) {M N0 : ℕ} (hg : ∀ e, N0 ≤ e → g (e + M) = g e) :
    ∃ lam : ℚ, ∀ n, N0 ≤ n + 1 →
      ∑ e ∈ range (n + M + 1), g e = ∑ e ∈ range (n + 1), g e + lam * M := by
  rcases Nat.eq_zero_or_pos M with rfl | hM
  · exact ⟨0, fun n _ => by simp⟩
  refine ⟨(∑ i ∈ range M, g (N0 + i)) / M, fun n hn => ?_⟩
  have hM' : (M : ℚ) ≠ 0 := by exact_mod_cast hM.ne'
  rw [show n + M + 1 = (n + 1) + M by omega, sum_range_add, window_sum_const g hg (n + 1) hn,
    div_mul_cancel₀ _ hM']

end Helpers

@[expose] public section

/-- **Asymptotic formula for higher $a$-numbers.** Let $p$ be a prime, let $d$ be a natural number
dividing $p - 1$, let $r \ge 1$, and for each natural number $n$ let $A_r(n)$ be the lattice-point
count for the $r$-th higher $a$-number at level $n$. Let $D_r$ be the prime-to-$p$ part of the
denominator of $d/((p - 1) r + (p + 1))$, and let
$M_r = \operatorname{lcm}(2, \operatorname{ord}_{D_r} p)$, where $\operatorname{ord}_{D_r} p$ is
the multiplicative order of $p$ modulo $D_r$. Then there are a positive integer $N_r$, a rational
number $\lambda_r$ and a function $\nu_r$ from the natural numbers to the rationals such that
$\nu_r(n + M_r) = \nu_r(n)$ for every $n \ge N_r$, and
$$A_r(n) = \frac{r}{r + (p + 1)/(p - 1)} \cdot \frac{d}{2(p + 1)} \cdot p^{2n} + \lambda_r n +
\nu_r(n)$$
for every $n \ge N_r$.

By Theorem 1 of the source, $A_r(n)$ is the higher $a$-number $a^r(X_n)$ of the $n$-th layer of
a $\mathbb{Z}_p$-tower with minimal break ratios and ramification invariant $d$; the source
states the periodicity as: the minimal period of $\nu_r$ divides $M_r$.

Source: Jeremy Booher, Jack Hsieh, Rakesh Rivera, Vincent Tran, James Upton, and Carol Wu,
*Higher a-Numbers in `ℤ_p`-Towers via Counting Lattice Points*, INTEGERS 26 (2026), Article A78,
Theorem 2 (`integers-2026-A78-thm-2`). -/
public theorem higherANumberLatticeCount_asymptotic (p d : ℕ) [Fact p.Prime]
    (hd : d ∣ p - 1) (r : ℕ) (hr : 0 < r) :
    ∃ N : ℕ, 0 < N ∧ ∃ lam : ℚ, ∃ ν : ℕ → ℚ,
      (∀ n ≥ N, ν (n + Nat.lcm 2
          (orderOf (p : ZMod (primeToPDen p ((d : ℚ) / (((p : ℚ) - 1) * r + (p + 1))))))) = ν n) ∧
      ∀ n ≥ N, higherANumberLatticeCount p d r n =
        r / (r + ((p : ℚ) + 1) / ((p : ℚ) - 1)) * (d / (2 * ((p : ℚ) + 1))) * (p : ℚ) ^ (2 * n) +
          lam * n + ν n
    := by
  have hp : p.Prime := Fact.out
  have hp1 := hp.one_lt
  have hp1' : 0 < p - 1 := by omega
  have hdpos : 0 < d := Nat.pos_of_dvd_of_pos hd hp1'
  have hdQ : (0 : ℚ) < d := by exact_mod_cast hdpos
  have hpQ : (1 : ℚ) < p := by exact_mod_cast hp1
  have hrQ : (0 : ℚ) < r := by exact_mod_cast hr
  set τ := towerTau p d with hτdef
  set γ := towerGamma p d r with hγdef
  -- basic facts on `τ` and `γ`
  have hτ1 : 1 ≤ τ := by
    rw [hτdef, towerTau, le_div_iff₀ hdQ, one_mul]
    have hdle : (d : ℚ) ≤ p - 1 := by
      rw [← Nat.cast_one, ← Nat.cast_sub hp.one_le]
      exact_mod_cast Nat.le_of_dvd hp1' hd
    linarith
  obtain ⟨k, hk⟩ := hd
  have hkQ : (p : ℚ) - 1 = d * k := by
    rw [← Nat.cast_one, ← Nat.cast_sub hp.one_le]
    exact_mod_cast hk
  have hγτ : γ = τ + ((k * r : ℕ) : ℚ) := by
    rw [hγdef, hτdef, towerGamma, towerTau, hkQ, Nat.cast_mul]
    field_simp
    ring
  have hγ1 : 1 ≤ γ := by
    rw [hγτ]
    have : (0 : ℚ) ≤ ((k * r : ℕ) : ℚ) := Nat.cast_nonneg _
    linarith
  have hτ0 : 0 < τ := by linarith
  have hγ0 : 0 < γ := by linarith
  have hγden : γ.den = τ.den := by rw [hγτ, Rat.add_natCast_den]
  have htauDen : tauDen p d = τ.den := rfl
  have hd' : d ∣ p - 1 := ⟨k, hk⟩
  -- the period
  have hγinv : γ⁻¹ = (d : ℚ) / (((p : ℚ) - 1) * r + (p + 1)) := by
    rw [hγdef, towerGamma, inv_div]
  have hτinv : τ⁻¹ = (d : ℚ) / ((p : ℚ) + 1) := by
    rw [hτdef, towerTau, inv_div]
  generalize hMdef : Nat.lcm 2 (orderOf (p : ZMod (primeToPDen p
    ((d : ℚ) / (((p : ℚ) - 1) * r + (p + 1)))))) = M
  have hMγ : primeToPDen p γ⁻¹ ∣ p ^ M - 1 := by
    rw [hγinv]
    exact dvd_pow_sub_one_of_orderOf_dvd hp.one_le (hMdef ▸ Nat.dvd_lcm_right _ _)
  have hMτ : primeToPDen p τ⁻¹ ∣ p ^ M - 1 := by
    refine dvd_pow_sub_one_of_dvd ?_ (hMdef ▸ Nat.dvd_lcm_left _ _)
    have h1 : (τ⁻¹.den : ℤ) ∣ (p : ℤ) + 1 := by
      have := Rat.den_dvd (d : ℤ) ((p : ℤ) + 1)
      rw [Rat.divInt_eq_div] at this
      push_cast at this
      rwa [hτinv]
    have h2 : τ⁻¹.den ∣ p + 1 := by exact_mod_cast h1
    refine (primeToPDen_dvd_den p _).trans (h2.trans (Dvd.intro (p - 1) ?_))
    zify [hp.one_le, Nat.one_le_pow 2 p hp.pos]
    ring
  -- the threshold
  set N0 := padicValNat p τ⁻¹.den + padicValNat p γ⁻¹.den + 1 with hN0
  have hτN : padicValNat p τ⁻¹.den < N0 := by omega
  have hγN : padicValNat p γ⁻¹.den < N0 := by omega
  -- the periodic summand
  set c : ℚ := 1 / 2 * (1 - 1 / (p : ℚ)) * (1 - 1 / (tauDen p d : ℚ)) with hc
  let g : ℕ → ℚ := fun e =>
    c * Int.fract (τ⁻¹ * (p : ℚ) ^ e) - deltaZeroSumCorrection p d τ⁻¹ e -
      c * Int.fract (γ⁻¹ * (p : ℚ) ^ e) + deltaZeroSumCorrection p d γ⁻¹ e
  have hmτ : tauDen p d * p ∣ (τ⁻¹).num.natAbs * p := by
    rw [inv_num_natAbs hτ0, htauDen]
  have hmγ : tauDen p d * p ∣ (γ⁻¹).num.natAbs * p := by
    rw [inv_num_natAbs hγ0, htauDen, hγden]
  have hg : ∀ e, N0 ≤ e → g (e + M) = g e := by
    intro e he
    simp only [g, deltaZeroSumCorrection]
    rw [fract_mul_pow_add p (inv_pos.mpr hτ0) hMτ (by omega),
      fract_mul_pow_add p (inv_pos.mpr hγ0) hMγ (by omega),
      floor_mul_pow_add_mod p (inv_pos.mpr hτ0) hMτ (by omega) hmτ,
      floor_mul_pow_add_mod p (inv_pos.mpr hγ0) hMγ (by omega) hmγ]
  obtain ⟨lam, hlam⟩ := partial_sum_shift g hg
  -- periodicity of the floor-sum corrections
  have hfsc : ∀ y : ℚ, 0 < y → primeToPDen p y⁻¹ ∣ p ^ M - 1 →
      padicValNat p y⁻¹.den < N0 → ∀ n, N0 ≤ n →
        floorSumCorrection p y (n + M) = floorSumCorrection p y n := by
    intro y hy hyM hyN n hn
    have hdiv : ∀ m, (p : ℚ) ^ m / y = y⁻¹ * (p : ℚ) ^ m := fun m => by
      rw [div_eq_inv_mul]
    have hm : primeToPDen p y ∣ (y⁻¹).num.natAbs * p := by
      rw [inv_num_natAbs hy]
      exact (primeToPDen_dvd_den p y).trans (dvd_mul_right _ _)
    simp only [floorSumCorrection, hdiv]
    rw [fract_mul_pow_add p (inv_pos.mpr hy) hyM (by omega),
      floor_mul_pow_add_mod p (inv_pos.mpr hy) hyM (by omega) hm]
  have hfscτ := hfsc τ hτ0 hMτ hτN
  have hfscγ := hfsc γ hγ0 hMγ hγN
  -- the constant and the main identity
  set K : ℚ := 1 / 2 * (1 - 1 / (tauDen p d : ℚ)) * (1 / p) * (τ⁻¹ - γ⁻¹) with hK
  have hcoef : (r : ℚ) / (r + ((p : ℚ) + 1) / ((p : ℚ) - 1)) * (d / (2 * ((p : ℚ) + 1))) =
      1 / 2 * (τ⁻¹ - γ⁻¹) := by
    rw [hτinv, hγinv]
    have h1 : (p : ℚ) - 1 ≠ 0 := by linarith
    have h2 : (p : ℚ) + 1 ≠ 0 := by linarith
    have h3 : ((p : ℚ) - 1) * r + (p + 1) ≠ 0 := by nlinarith
    have h4 : (r : ℚ) + ((p : ℚ) + 1) / ((p : ℚ) - 1) ≠ 0 := by
      have : 0 < ((p : ℚ) + 1) / ((p : ℚ) - 1) := div_pos (by linarith) (by linarith)
      linarith
    field_simp
    ring
  have hA : ∀ n, higherANumberLatticeCount p d r n =
      1 / 2 * (τ⁻¹ - γ⁻¹) * (p : ℚ) ^ (2 * n) + K +
        (floorSumCorrection p τ n - floorSumCorrection p γ n) + ∑ e ∈ range (n + 1), g e := by
    intro n
    have hsum : ∑ e ∈ range (n + 1), g e =
        c * ∑ e ∈ range (n + 1), Int.fract (τ⁻¹ * (p : ℚ) ^ e) -
          ∑ e ∈ range (n + 1), deltaZeroSumCorrection p d τ⁻¹ e -
          c * ∑ e ∈ range (n + 1), Int.fract (γ⁻¹ * (p : ℚ) ^ e) +
          ∑ e ∈ range (n + 1), deltaZeroSumCorrection p d γ⁻¹ e := by
      simp only [g, sum_add_distrib, sum_sub_distrib, mul_sum]
    rw [(higherANumberLatticeCount_eq_sums p d hd' r n).2, sum_floor_difference p d hd' r n,
      sum_higherANumberDelta_eq p d hd' hτ1 n, sum_higherANumberDelta_eq p d hd' hγ1 n, hsum,
      hK, hc]
    ring
  refine ⟨N0, by omega, lam,
    fun n => K + (floorSumCorrection p τ n - floorSumCorrection p γ n) +
      ∑ e ∈ range (n + 1), g e - lam * n, ?_, ?_⟩
  · intro n hn
    have hs := hlam n (by omega)
    simp only
    rw [hfscτ n hn, hfscγ n hn, hs]
    push_cast
    ring
  · intro n _
    rw [hA n, hcoef]
    ring

end

end MetaMathlibExt
