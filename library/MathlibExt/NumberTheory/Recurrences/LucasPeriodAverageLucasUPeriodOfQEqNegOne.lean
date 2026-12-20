/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.NumberTheory.Recurrences.LucasPeriodAverage
import Mathlib.Tactic.NormNum
import Mathlib.Algebra.Group.Commute.Units
import Mathlib.Algebra.Prime.Lemmas
import Mathlib.Data.Nat.Prime.Int
import MathlibExt.NumberTheory.Recurrences.LucasSequenceAddition
import MathlibExt.NumberTheory.Recurrences.LucasSequenceModTwo
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring
import Mathlib.NumberTheory.LegendreSymbol.JacobiSymbol
import MathlibExt.NumberTheory.Recurrences.LucasDoublingDivisibility


/-!
# Period and restricted period of Lucas sequences with `Q = -1`

Throughout, the modulus is an integer at least two.
Cassini's identity bounds the order of the restricted-period multiplier by four.
The full period is the restricted period, twice it, or four times it. For odd prime
powers its value is determined by the restricted period modulo four. The full period
is even except possibly modulo two with odd first parameter.

## References

* Michal Křížek and Lawrence Somer, *Period Lengths Modulo n and Average of Terms of
  Second Order Linear Recurrences*, INTEGERS 24 (2024), Article A36, Corollary 3.1.
-/

namespace MetaMathlibExt

@[expose] public section

private theorem multiplier_sq (params : LucasSequenceParams) (hq : params.q = -1)
    (m r : ℕ) (hr : (m : ℤ) ∣ lucasU params r) :
    (lucasU params (r + 1) : ZMod m) ^ 2 = (-1 : ZMod m) ^ r := by
  have h := congrArg (fun z : ℤ => (z : ZMod m)) (lucasU_cassini params r)
  have hz : (lucasU params r : ZMod m) = 0 :=
    (ZMod.intCast_zmod_eq_zero_iff_dvd _ m).mpr hr
  simpa [hq, hz] using h

private theorem multiplier_four (params : LucasSequenceParams) (hq : params.q = -1)
    (m r : ℕ) (hr : (m : ℤ) ∣ lucasU params r) :
    (lucasU params (r + 1) : ZMod m) ^ 4 = 1 := by
  calc
    (lucasU params (r + 1) : ZMod m) ^ 4 =
        ((lucasU params (r + 1) : ZMod m) ^ 2) ^ 2 := by ring
    _ = ((-1 : ZMod m) ^ r) ^ 2 := by rw [multiplier_sq params hq m r hr]
    _ = 1 := by rw [← pow_mul, Nat.mul_comm r 2, pow_mul]; simp

private theorem next_coprime_of_zero (params : LucasSequenceParams) (hq : params.q = -1)
    (m r : ℕ) (hr : (m : ℤ) ∣ lucasU params r) :
    IsCoprime (lucasU params (r + 1)) (m : ℤ) := by
  have hc := lucasU_cassini params r
  rw [hq] at hc
  have hd : ((-1 : ℤ) ^ r) ^ 2 = 1 := by
    rw [← pow_mul, Nat.mul_comm r 2, pow_mul]; simp
  obtain ⟨k, hk⟩ := dvd_mul_of_dvd_left hr (lucasU params (r + 2))
  refine ⟨(-1) ^ r * lucasU params (r + 1), -((-1) ^ r * k), ?_⟩
  linear_combination (-1 : ℤ) ^ r * hc + (-1 : ℤ) ^ r * hk + hd

private theorem period_candidates (params : LucasSequenceParams) (hq : params.q = -1)
    (m : ℕ) (hm : 0 < m) :
    lucasUPeriod params m = lucasURestrictedPeriod params m ∨
      lucasUPeriod params m = 2 * lucasURestrictedPeriod params m ∨
      lucasUPeriod params m = 4 * lucasURestrictedPeriod params m := by
  have hcop : IsCoprime (m : ℤ) params.q := by
    rw [hq]
    exact ⟨0, -1, by ring⟩
  obtain ⟨hπpos, hρpos, -, hshift⟩ :=
    lucasUPeriod_isPeriod_of_secondOrder params m hm hcop _ (lucasU_add_two params)
  let π := lucasUPeriod params m
  let ρ := lucasURestrictedPeriod params m
  let M : ZMod m := lucasU params (ρ + 1)
  have hρzero : (m : ℤ) ∣ lucasU params ρ := by
    simpa only [Nat.zero_add, lucasU_zero, mul_zero, Int.modEq_zero_iff_dvd] using hshift 0
  have hMfour : M ^ 4 = 1 := multiplier_four params hq m ρ hρzero
  have hMunit : IsUnit M := IsUnit.of_pow_eq_one hMfour (by decide)
  have hcast (n : ℕ) : (lucasU params (n + ρ) : ZMod m) =
      M * (lucasU params n : ZMod m) := by
    simpa only [Int.cast_mul] using (ZMod.intCast_eq_intCast_iff _ _ m).mpr (hshift n)
  have hblocks (k n : ℕ) : (lucasU params (n + k * ρ) : ZMod m) =
      M ^ k * (lucasU params n : ZMod m) := by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [Nat.succ_mul, ← Nat.add_assoc, hcast, ih, pow_succ]
      ring
  have hπfour : π ∣ 4 * ρ := by
    apply (lucasUPeriod_dvd_iff params m _).mpr
    constructor
    · apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ m).mp
      simpa only [Nat.zero_add, lucasU_zero, Int.cast_zero, mul_zero] using hblocks 4 0
    · apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ m).mp
      rw [Int.cast_sub, Int.cast_one]
      apply sub_eq_zero.mpr
      simpa only [lucasU_one, Int.cast_one, hMfour, one_mul, Nat.add_comm] using hblocks 4 1
  obtain ⟨hπzero, -⟩ := (lucasUPeriod_dvd_iff params m π).mp dvd_rfl
  have hρle : ρ ≤ π :=
    lucasURestrictedPeriod_le_of_return params m π hπpos hπzero
      (next_coprime_of_zero params hq m π hπzero)
  have hgap (h : π < 2 * ρ) : π = ρ := by
    by_contra hne
    have hrpos : 0 < π - ρ := by omega
    have hrzero : (m : ℤ) ∣ lucasU params (π - ρ) := by
      apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ m).mp
      apply hMunit.mul_left_cancel
      have hπcast := (ZMod.intCast_zmod_eq_zero_iff_dvd _ m).mpr hπzero
      simpa [Nat.sub_add_cancel hρle, hπcast] using (hcast (π - ρ)).symm
    have hrle := lucasURestrictedPeriod_le_of_return params m (π - ρ) hrpos hrzero
      (next_coprime_of_zero params hq m (π - ρ) hrzero)
    omega
  obtain ⟨k, hk⟩ := hπfour
  have hkpos : 0 < k := by
    by_contra h
    have : k = 0 := by omega
    simp [this] at hk
    omega
  have hkbound : k ≤ 4 := by
    apply Nat.le_of_mul_le_mul_left (c := π) (by omega : π * k ≤ π * 4) hπpos
  have hkcases : k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 := by omega
  rcases hkcases with rfl | rfl | rfl | rfl
  · right; right; omega
  · right; left; omega
  · have heq := hgap (by omega)
    omega
  · left; omega

private theorem multiplier_sign_of_prime_power (a : ℤ) (ℓ i : ℕ) (hℓ : ℓ.Prime)
    (hℓ2 : ℓ ≠ 2) (h : (ℓ : ℤ) ^ i ∣ a ^ 2 - 1) :
    (ℓ : ℤ) ^ i ∣ a - 1 ∨ (ℓ : ℤ) ^ i ∣ a + 1 := by
  have hp : Prime (ℓ : ℤ) := Int.prime_ofNat_iff.mpr hℓ
  have hprod : (ℓ : ℤ) ^ i ∣ (a - 1) * (a + 1) := by
    convert h using 1; ring
  have hnotboth (hminus : (ℓ : ℤ) ∣ a - 1) : ¬ (ℓ : ℤ) ∣ a + 1 := by
    intro hplus
    have htwo : (ℓ : ℤ) ∣ 2 := by
      convert dvd_sub hplus hminus using 1; ring
    have htwoNat : ℓ ∣ 2 := by exact_mod_cast htwo
    rcases (Nat.dvd_prime Nat.prime_two).mp htwoNat with h1 | h2
    · exact hℓ.ne_one h1
    · exact hℓ2 h2
  by_cases hminus : (ℓ : ℤ) ∣ a - 1
  · exact Or.inl (hp.pow_dvd_of_dvd_mul_right i (hnotboth hminus) hprod)
  · exact Or.inr (hp.pow_dvd_of_dvd_mul_left i hminus hprod)

open MathlibExt.NumberTheory.Recurrences.KruchininPerminovaHadamardWanted in
private theorem half_return_le (params : LucasSequenceParams) (hq : params.q = -1)
    (m t : ℕ) (ht : 0 < t) (hcop : IsCoprime (m : ℤ) 2)
    (hzero : (m : ℤ) ∣ lucasU params (2 * t))
    (hnext : (m : ℤ) ∣ lucasU params (2 * t + 1) - (-1) ^ t) :
    lucasURestrictedPeriod params m ≤ t := by
  have hc := lucasU_cassini params t
  have heven := (lucasU_two_mul_and_lucasU_dvd params).1 t
  have hodd := (lucasU_two_mul_and_lucasU_dvd params).2.1 t
  have hv := lucasV_eq_two_mul_lucasU_add_one_sub params t
  rw [hq] at hc hodd
  rw [lucasU_add_two, hq] at hc
  have heq : 2 * (-1 : ℤ) ^ t * lucasU params t =
      lucasU params (2 * t) * lucasU params (t + 1) -
        lucasU params t * (lucasU params (2 * t + 1) - (-1) ^ t) := by
    linear_combination -lucasU params (t + 1) * heven -
      lucasU params t * lucasU params (t + 1) * hv + lucasU params t * hodd -
      lucasU params t * hc
  have htwod : (m : ℤ) ∣ 2 * (-1 : ℤ) ^ t * lucasU params t := by
    rw [heq]
    exact dvd_sub (dvd_mul_of_dvd_left hzero _) (dvd_mul_of_dvd_right hnext _)
  have hd : ((-1 : ℤ) ^ t) ^ 2 = 1 := by
    rw [← pow_mul, Nat.mul_comm t 2, pow_mul]; simp
  have hcopd : IsCoprime (m : ℤ) ((-1 : ℤ) ^ t) :=
    ⟨0, (-1) ^ t, by nlinarith [hd]⟩
  have hsmall : (m : ℤ) ∣ lucasU params t :=
    (hcop.mul_right hcopd).dvd_of_dvd_mul_left htwod
  exact lucasURestrictedPeriod_le_of_return params m t ht hsmall
    (next_coprime_of_zero params hq m t hsmall)

private theorem full_period_even (params : LucasSequenceParams) (hq : params.q = -1)
    (m : ℕ) (hm : 2 ≤ m) (hex : ¬ (m = 2 ∧ Odd params.p)) :
    Even (lucasUPeriod params m) := by
  obtain ⟨hzero, hone⟩ :=
    (lucasUPeriod_dvd_iff params m (lucasUPeriod params m)).mp dvd_rfl
  by_cases hm2 : m = 2
  · have hp : Even params.p := by
      rcases Int.even_or_odd params.p with h | h
      · exact h
      · exact (hex ⟨hm2, h⟩).elim
    have h2 : ¬ 2 ∣ Int.gcd params.p params.q := by simp [hq]
    have hqodd : Odd params.q := by rw [hq]; norm_num
    have hmod := (lucasU_mod_two params h2).2.2.1 hp hqodd
    apply even_iff_two_dvd.mpr
    apply (hmod.1 _).mp
    simpa only [hm2, Nat.cast_ofNat] using hzero
  · have hs := multiplier_sq params hq m (lucasUPeriod params m) hzero
    have honecast : (lucasU params (lucasUPeriod params m + 1) : ZMod m) = 1 := by
      apply sub_eq_zero.mp
      simpa only [Int.cast_sub, Int.cast_one] using
        (ZMod.intCast_zmod_eq_zero_iff_dvd _ m).mpr hone
    rw [honecast, one_pow] at hs
    rcases Nat.even_or_odd (lucasUPeriod params m) with he | ho
    · exact he
    · rw [ho.neg_one_pow] at hs
      have htwo : (m : ℤ) ∣ 2 := by
        simpa using (ZMod.intCast_eq_intCast_iff_dvd_sub (-1) 1 m).mp (by simpa using hs.symm)
      have htwoNat : m ∣ 2 := by exact_mod_cast htwo
      rcases (Nat.dvd_prime Nat.prime_two).mp htwoNat with h1 | h2
      · omega
      · exact (hm2 h2).elim

/-- **Period and restricted period of Lucas sequences with $Q = -1$.** Let $U$ be the Lucas
sequence with integer parameters $P$ and $Q = -1$, where the pair $(P, Q)$ is nondegenerate, and
write $\pi(m)$ and $\rho(m)$ for the period and the restricted period of $U$ modulo $m$. Let
$m \ge 2$. Then $\pi(m)$ equals $\rho(m)$, $2\rho(m)$ or $4\rho(m)$. If $m = \ell^i$ for an odd
prime $\ell$ and some $i \ge 1$, then $\pi(m) = \rho(m)$ when $\rho(m) \equiv 2 \pmod 4$,
$\pi(m) = 2\rho(m)$ when $\rho(m) \equiv 0 \pmod 4$, and $\pi(m) = 4\rho(m)$ when $\rho(m)$ is
odd. Finally, $\pi(m)$ is even unless $m = 2$ and $P$ is odd.

Source: Michal Křížek and Lawrence Somer, *Period Lengths Modulo n and Average of Terms of
Second Order Linear Recurrences*, INTEGERS 24 (2024), Article A36, Corollary 3.1
(`integers-2024-A36-cor-3-1`). -/
public theorem lucasUPeriod_of_q_eq_neg_one (params : LucasSequenceParams)
    (hq : params.q = -1) (hnd : IsNondegenerateLucasPair params.p params.q) (m : ℕ) (hm : 2 ≤ m) :
    (lucasUPeriod params m = lucasURestrictedPeriod params m ∨
      lucasUPeriod params m = 2 * lucasURestrictedPeriod params m ∨
      lucasUPeriod params m = 4 * lucasURestrictedPeriod params m) ∧
    (∀ ℓ i : ℕ, ℓ.Prime → ℓ ≠ 2 → 1 ≤ i → m = ℓ ^ i →
      (lucasURestrictedPeriod params m % 4 = 2 →
          lucasUPeriod params m = lucasURestrictedPeriod params m) ∧
      (lucasURestrictedPeriod params m % 4 = 0 →
          lucasUPeriod params m = 2 * lucasURestrictedPeriod params m) ∧
      (lucasURestrictedPeriod params m % 2 = 1 →
          lucasUPeriod params m = 4 * lucasURestrictedPeriod params m)) ∧
    (¬ (m = 2 ∧ Odd params.p) → Even (lucasUPeriod params m))
    := by
  have _ := hnd
  have hmpos : 0 < m := by omega
  have hcop : IsCoprime (m : ℤ) params.q := by
    rw [hq]
    exact ⟨0, -1, by ring⟩
  obtain ⟨hπpos, hρpos, -, hshift⟩ :=
    lucasUPeriod_isPeriod_of_secondOrder params m hmpos hcop _ (lucasU_add_two params)
  let π := lucasUPeriod params m
  let ρ := lucasURestrictedPeriod params m
  let M : ZMod m := lucasU params (ρ + 1)
  have hρzero : (m : ℤ) ∣ lucasU params ρ := by
    simpa only [Nat.zero_add, lucasU_zero, mul_zero, Int.modEq_zero_iff_dvd] using hshift 0
  have hρcast : (lucasU params ρ : ZMod m) = 0 :=
    (ZMod.intCast_zmod_eq_zero_iff_dvd _ m).mpr hρzero
  have hcast (n : ℕ) : (lucasU params (n + ρ) : ZMod m) =
      M * (lucasU params n : ZMod m) := by
    simpa only [Int.cast_mul] using (ZMod.intCast_eq_intCast_iff _ _ m).mpr (hshift n)
  have hnexttwo : (lucasU params (2 * ρ + 1) : ZMod m) = M ^ 2 := by
    simpa only [show ρ + 1 + ρ = 2 * ρ + 1 by omega, pow_two] using hcast (ρ + 1)
  obtain ⟨hπzero, hπone⟩ := (lucasUPeriod_dvd_iff params m π).mp dvd_rfl
  have hπcast : (lucasU params (π + 1) : ZMod m) = 1 := by
    apply sub_eq_zero.mp
    simpa only [Int.cast_sub, Int.cast_one] using
      (ZMod.intCast_zmod_eq_zero_iff_dvd _ m).mpr hπone
  have hρle : ρ ≤ π :=
    lucasURestrictedPeriod_le_of_return params m π hπpos hπzero
      (next_coprime_of_zero params hq m π hπzero)
  have hπeq (hM : M = 1) : π = ρ := by
    apply le_antisymm _ hρle
    apply Nat.le_of_dvd hρpos
    apply (lucasUPeriod_dvd_iff params m ρ).mpr
    refine ⟨hρzero, ?_⟩
    apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ m).mp
    rw [Int.cast_sub, Int.cast_one]
    change M - 1 = 0
    rw [hM, sub_self]
  have hπtwo (hM : M ^ 2 = 1) : π ≤ 2 * ρ := by
    apply Nat.le_of_dvd (by omega : 0 < 2 * ρ)
    apply (lucasUPeriod_dvd_iff params m _).mpr
    constructor
    · apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ m).mp
      simpa only [show ρ + ρ = 2 * ρ by omega, hρcast, mul_zero] using hcast ρ
    · apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ m).mp
      simp only [Int.cast_sub, Int.cast_one, hnexttwo, hM, sub_self]
  have hmain := period_candidates params hq m hmpos
  change π = ρ ∨ π = 2 * ρ ∨ π = 4 * ρ at hmain
  refine ⟨hmain, ?_, full_period_even params hq m hm⟩
  intro ℓ i hℓ hℓ2 hi hmℓ
  have hmodd : Odd m := by
    rw [hmℓ]
    exact (hℓ.odd_of_ne_two hℓ2).pow
  have hm3 : 3 ≤ m := by
    have hmod2 := Nat.odd_iff.mp hmodd
    omega
  have hneg : (-1 : ZMod m) ≠ 1 := by
    intro h
    have hd : (m : ℤ) ∣ 2 := by
      simpa using (ZMod.intCast_eq_intCast_iff_dvd_sub (-1) 1 m).mp (by simpa using h)
    have hdNat : m ∣ 2 := by exact_mod_cast hd
    have := Nat.le_of_dvd (by decide : 0 < 2) hdNat
    omega
  have hhalf (t : ℕ) (ht : ρ = 2 * t) : M ≠ (-1 : ZMod m) ^ t := by
    intro hMt
    have htz : (m : ℤ) ∣ lucasU params (2 * t) := by simpa only [ht] using hρzero
    have htn : (m : ℤ) ∣ lucasU params (2 * t + 1) - (-1) ^ t := by
      apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ m).mp
      rw [Int.cast_sub, Int.cast_pow, Int.cast_neg, Int.cast_one, ← ht]
      change M - (-1 : ZMod m) ^ t = 0
      rw [hMt, sub_self]
    have hmcop : IsCoprime (m : ℤ) 2 := by
      have ho : Odd (m : ℤ) := by exact_mod_cast hmodd
      exact ho.isCoprime_two
    have hle := half_return_le params hq m t (by omega : 0 < t) hmcop htz htn
    omega
  have hsign (he : Even ρ) : M = 1 ∨ M = -1 := by
    have hMsq : M ^ 2 = 1 := by
      rw [multiplier_sq params hq m ρ hρzero, he.neg_one_pow]
    have hdiv : (ℓ : ℤ) ^ i ∣ lucasU params (ρ + 1) ^ 2 - 1 := by
      rw [← Nat.cast_pow, ← hmℓ]
      apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ m).mp
      rw [Int.cast_sub, Int.cast_pow, Int.cast_one]
      change M ^ 2 - 1 = 0
      rw [hMsq, sub_self]
    rcases multiplier_sign_of_prime_power _ ℓ i hℓ hℓ2 hdiv with h1 | hn
    · left
      have hd : (m : ℤ) ∣ lucasU params (ρ + 1) - 1 := by simpa only [hmℓ, Nat.cast_pow] using h1
      have hz := (ZMod.intCast_zmod_eq_zero_iff_dvd _ m).mpr hd
      simpa only [Int.cast_sub, Int.cast_one, sub_eq_zero] using hz
    · right
      have hd : (m : ℤ) ∣ lucasU params (ρ + 1) + 1 := by simpa only [hmℓ, Nat.cast_pow] using hn
      have hz := (ZMod.intCast_zmod_eq_zero_iff_dvd _ m).mpr hd
      have hz' : M + 1 = 0 := by simpa only [Int.cast_add, Int.cast_one] using hz
      linear_combination hz'
  refine ⟨?_, ?_, ?_⟩
  · intro hmod
    have he : Even ρ := Nat.even_iff.mpr (by omega)
    have hsg := hsign he
    obtain ⟨t, ht⟩ := he
    have ht' : ρ = 2 * t := by omega
    have ho : Odd t := Nat.odd_iff.mpr (by omega)
    rcases hsg with h1 | hn
    · exact hπeq h1
    · exact (hhalf t ht' (by simpa only [ho.neg_one_pow] using hn)).elim
  · intro hmod
    have he : Even ρ := Nat.even_iff.mpr (by omega)
    have hsg := hsign he
    obtain ⟨t, ht⟩ := he
    have ht' : ρ = 2 * t := by omega
    have het : Even t := Nat.even_iff.mpr (by omega)
    rcases hsg with h1 | hn
    · exact (hhalf t ht' (by simpa only [het.neg_one_pow] using h1)).elim
    · have hbound := hπtwo (by rw [hn]; norm_num)
      rcases hmain with h1 | h2 | h4
      · have hMone : M = 1 := by simpa only [h1] using hπcast
        exact (hneg (hn.symm.trans hMone)).elim
      · exact h2
      · omega
  · intro hmod
    have ho : Odd ρ := Nat.odd_iff.mpr hmod
    have hMneg : M ^ 2 = -1 := by
      rw [multiplier_sq params hq m ρ hρzero, ho.neg_one_pow]
    rcases hmain with h1 | h2 | h4
    · have hMone : M = 1 := by simpa only [h1] using hπcast
      rw [hMone, one_pow] at hMneg
      exact (hneg hMneg.symm).elim
    · have hMone : M ^ 2 = 1 := by
        rw [← hnexttwo]
        simpa only [h2] using hπcast
      exact (hneg (hMneg.symm.trans hMone)).elim
    · exact h4


end

end MetaMathlibExt
