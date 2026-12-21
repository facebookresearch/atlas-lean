/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.NumberTheory.Recurrences.LucasPeriodAverage
import MathlibExt.NumberTheory.Recurrences.LucasSequenceAddition
import Mathlib.Algebra.Ring.Parity
import Mathlib.Data.Int.ModEq
import Mathlib.Data.Nat.Prime.Int
import Mathlib.NumberTheory.LegendreSymbol.Basic
import Mathlib.RingTheory.Coprime.Lemmas
import Mathlib.RingTheory.PrincipalIdealDomain
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Primes dividing the discriminant when `Q = ±1`

This module proves `lucasUPeriod_prime_dvd_discr`: for a Lucas sequence `U(P, Q)` and a prime
`ℓ` dividing its discriminant `P^2 - 4Q`, if `Q = -1` then `ℓ = 2` or `ℓ % 4 = 1`;
if `Q = 1` then `P ≡ 2` or `P ≡ -2` modulo `ℓ`, and moreover at prime powers `ℓ^i`
with `ℓ > 2` the period equals the restricted period when `P ≡ 2`, and twice it when `P ≡ -2`.
All auxiliary lemmas are private.

## References

* Michal Křížek and Lawrence Somer, *Period Lengths Modulo n and Average of Terms of
  Second Order Linear Recurrences*, INTEGERS 24 (2024), Article A36, Theorem 3.2.
-/

namespace MetaMathlibExt

@[expose] public section

private theorem eq_two_or_mod_four_eq_one_of_q_neg_one
    (params : LucasSequenceParams) (ℓ : ℕ)
    (hℓ : ℓ.Prime) (hD : (ℓ : ℤ) ∣ params.p ^ 2 - 4 * params.q)
    (hq : params.q = -1) : ℓ = 2 ∨ ℓ % 4 = 1 := by
  by_cases h2 : ℓ = 2
  · exact Or.inl h2
  · have hℓ2 : 2 < ℓ := by
      have h := hℓ.two_le
      omega
    have : Fact ℓ.Prime := ⟨hℓ⟩
    have hcast : ((params.p ^ 2 - 4 * params.q : ℤ) : ZMod ℓ) = 0 :=
      (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr hD
    rw [hq] at hcast
    push_cast at hcast
    have hD' : (params.p : ZMod ℓ) ^ 2 = -((2 : ZMod ℓ) ^ 2) := by
      linear_combination hcast
    have h2ne : (2 : ZMod ℓ) ≠ 0 := by
      intro hcon
      have hcon' : ((2 : ℕ) : ZMod ℓ) = 0 := by exact_mod_cast hcon
      have hdvd : ℓ ∣ 2 := (ZMod.natCast_eq_zero_iff 2 ℓ).mp hcon'
      have hle := Nat.le_of_dvd (by norm_num) hdvd
      omega
    have hmod : ℓ % 4 ≠ 3 :=
      ZMod.mod_four_ne_three_of_sq_eq_neg_sq' h2ne hD'
    have hodd : Odd ℓ := hℓ.odd_of_ne_two h2
    have h2mod : ℓ % 2 = 1 := by
      obtain ⟨k, hk⟩ := hodd
      omega
    right
    omega

private theorem modeq_two_or_neg_two_of_q_one
    (params : LucasSequenceParams) (ℓ : ℕ)
    (hℓ : ℓ.Prime) (hD : (ℓ : ℤ) ∣ params.p ^ 2 - 4 * params.q)
    (hq : params.q = 1) : params.p ≡ 2 [ZMOD ℓ] ∨ params.p ≡ -2 [ZMOD ℓ] := by
  have : Fact ℓ.Prime := ⟨hℓ⟩
  have hcast : ((params.p ^ 2 - 4 * params.q : ℤ) : ZMod ℓ) = 0 :=
    (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr hD
  rw [hq] at hcast
  push_cast at hcast
  have hfac : ((params.p : ZMod ℓ) - 2) * ((params.p : ZMod ℓ) + 2) = 0 := by
    linear_combination hcast
  rcases mul_eq_zero.mp hfac with h1 | h2
  · left
    have heq : (params.p : ZMod ℓ) = (2 : ℤ) := by
      have h1' : (params.p : ZMod ℓ) - 2 = 0 := h1
      have : (params.p : ZMod ℓ) = 2 := by linear_combination h1'
      exact_mod_cast this
    exact (ZMod.intCast_eq_intCast_iff _ _ _).mp heq
  · right
    have heq : (params.p : ZMod ℓ) = (-2 : ℤ) := by
      have h2' : (params.p : ZMod ℓ) + 2 = 0 := h2
      have : (params.p : ZMod ℓ) = -2 := by linear_combination h2'
      exact_mod_cast this
    exact (ZMod.intCast_eq_intCast_iff _ _ _).mp heq

private theorem lucasU_cast_eq_cast_of_p_modeq_two
    (params : LucasSequenceParams) (ℓ : ℕ)
    (hP : params.p ≡ 2 [ZMOD ℓ]) (hq : params.q = 1) :
    ∀ n, (lucasU params n : ZMod ℓ) = (n : ZMod ℓ) := by
  have hPcast : (params.p : ZMod ℓ) = 2 := by
    have h := (ZMod.intCast_eq_intCast_iff _ _ _).mpr hP
    simpa using h
  have hqcast : (params.q : ZMod ℓ) = 1 := by
    rw [hq]
    simp
  intro n
  induction n using Nat.twoStepInduction with
  | zero => simp [lucasU]
  | one => simp [lucasU]
  | more n ih0 ih1 =>
    have hrec := lucasU_add_two params n
    have hcast : (lucasU params (n + 2) : ZMod ℓ) =
        (params.p : ZMod ℓ) * (lucasU params (n + 1) : ZMod ℓ) -
        (params.q : ZMod ℓ) * (lucasU params n : ZMod ℓ) := by
      have h := congrArg (fun x : ℤ => (x : ZMod ℓ)) hrec
      simpa using h
    rw [hcast, hPcast, hqcast, ih0, ih1]
    push_cast
    ring

private theorem lucasU_cast_eq_of_p_modeq_neg_two
    (params : LucasSequenceParams) (ℓ : ℕ)
    (hP : params.p ≡ -2 [ZMOD ℓ]) (hq : params.q = 1) :
    ∀ n, (lucasU params n : ZMod ℓ) = (n : ZMod ℓ) * (-1 : ZMod ℓ) ^ (n + 1) := by
  have hPcast : (params.p : ZMod ℓ) = -2 := by
    have h := (ZMod.intCast_eq_intCast_iff _ _ _).mpr hP
    simpa using h
  have hqcast : (params.q : ZMod ℓ) = 1 := by
    rw [hq]
    simp
  intro n
  induction n using Nat.twoStepInduction with
  | zero => simp [lucasU]
  | one => simp [lucasU]
  | more n ih0 ih1 =>
    have hrec := lucasU_add_two params n
    have hcast : (lucasU params (n + 2) : ZMod ℓ) =
        (params.p : ZMod ℓ) * (lucasU params (n + 1) : ZMod ℓ) -
        (params.q : ZMod ℓ) * (lucasU params n : ZMod ℓ) := by
      have h := congrArg (fun x : ℤ => (x : ZMod ℓ)) hrec
      simpa using h
    have e1 : (-1 : ZMod ℓ) ^ (n + 1 + 1) = -(-1 : ZMod ℓ) ^ (n + 1) := by
      rw [pow_succ]
      ring
    have e2 : (-1 : ZMod ℓ) ^ (n + 2 + 1) = (-1 : ZMod ℓ) ^ (n + 1) := by
      have h1 : n + 2 + 1 = (n + 1) + 2 := by omega
      have h2 : (-1 : ZMod ℓ) ^ 2 = 1 := by ring
      rw [h1, pow_add, h2, mul_one]
    rw [hcast, hPcast, hqcast, ih0, ih1, e1, e2]
    push_cast
    ring

private theorem lucasV_cast_eq_of_p_modeq_neg_two
    (params : LucasSequenceParams) (ℓ : ℕ)
    (hP : params.p ≡ -2 [ZMOD ℓ]) (hq : params.q = 1) :
    ∀ n, (lucasV params n : ZMod ℓ) = 2 * (-1 : ZMod ℓ) ^ n := by
  have hPcast : (params.p : ZMod ℓ) = -2 := by
    have h := (ZMod.intCast_eq_intCast_iff _ _ _).mpr hP
    simpa using h
  have hqcast : (params.q : ZMod ℓ) = 1 := by
    rw [hq]
    simp
  intro n
  induction n using Nat.twoStepInduction with
  | zero => simp [lucasV]
  | one =>
    change (params.p : ZMod ℓ) = 2 * (-1 : ZMod ℓ) ^ 1
    rw [hPcast]
    simp
  | more n ih0 ih1 =>
    have hrec : lucasV params (n + 2) =
        params.p * lucasV params (n + 1) - params.q * lucasV params n := rfl
    have hcast : (lucasV params (n + 2) : ZMod ℓ) =
        (params.p : ZMod ℓ) * (lucasV params (n + 1) : ZMod ℓ) -
        (params.q : ZMod ℓ) * (lucasV params n : ZMod ℓ) := by
      have h := congrArg (fun x : ℤ => (x : ZMod ℓ)) hrec
      simpa using h
    have e : (-1 : ZMod ℓ) ^ (n + 2) = (-1 : ZMod ℓ) ^ n := by
      have h2 : (-1 : ZMod ℓ) ^ 2 = 1 := by ring
      rw [pow_add, h2, mul_one]
    have e' : (-1 : ZMod ℓ) ^ (n + 1) = -(-1 : ZMod ℓ) ^ n := by
      rw [pow_succ]
      ring
    rw [hcast, hPcast, hqcast, ih0, ih1, e, e']
    ring

private theorem isCoprime_prime_pow_of_not_dvd
    (ℓ : ℕ) (hℓ : ℓ.Prime) (x : ℤ) (i : ℕ)
    (hx : ¬(ℓ : ℤ) ∣ x) : IsCoprime (((ℓ ^ i : ℕ)) : ℤ) x := by
  have hprime : Prime (ℓ : ℤ) := Nat.prime_iff_prime_int.mp hℓ
  have hcop : IsCoprime (ℓ : ℤ) x := hprime.coprime_iff_not_dvd.mpr hx
  have hpow : IsCoprime ((ℓ : ℤ) ^ i) x := hcop.pow_left
  have hcast : (((ℓ ^ i : ℕ)) : ℤ) = (ℓ : ℤ) ^ i := by
    push_cast
    ring
  rw [hcast]
  exact hpow

private theorem dvd_sub_one_of_sq_sub_one_of_modeq_one
    (ℓ : ℕ) (hℓ : ℓ.Prime) (hℓ2 : 2 < ℓ) (i : ℕ) (M : ℤ)
    (hM2 : (((ℓ ^ i : ℕ)) : ℤ) ∣ M ^ 2 - 1)
    (hM1 : (M : ZMod ℓ) = 1) : (((ℓ ^ i : ℕ)) : ℤ) ∣ M - 1 := by
  have hfac : M ^ 2 - 1 = (M - 1) * (M + 1) := by ring
  rw [hfac] at hM2
  have hnot : ¬(ℓ : ℤ) ∣ M + 1 := by
    intro hdvd
    have h0 : ((M + 1 : ℤ) : ZMod ℓ) = 0 :=
      (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr hdvd
    push_cast at h0
    rw [hM1] at h0
    have h2 : (2 : ZMod ℓ) = 0 := by linear_combination h0
    have h2' : ((2 : ℕ) : ZMod ℓ) = 0 := by exact_mod_cast h2
    have hdvd2 : ℓ ∣ 2 := (ZMod.natCast_eq_zero_iff 2 ℓ).mp h2'
    have hle := Nat.le_of_dvd (by norm_num) hdvd2
    omega
  have hcop : IsCoprime (((ℓ ^ i : ℕ)) : ℤ) (M + 1) :=
    isCoprime_prime_pow_of_not_dvd ℓ hℓ (M + 1) i hnot
  exact hcop.dvd_of_dvd_mul_right hM2

private theorem dvd_add_one_of_sq_sub_one_of_modeq_neg_one
    (ℓ : ℕ) (hℓ : ℓ.Prime) (hℓ2 : 2 < ℓ) (i : ℕ) (M : ℤ)
    (hM2 : (((ℓ ^ i : ℕ)) : ℤ) ∣ M ^ 2 - 1)
    (hMneg : (M : ZMod ℓ) = -1) : (((ℓ ^ i : ℕ)) : ℤ) ∣ M + 1 := by
  have hfac : M ^ 2 - 1 = (M + 1) * (M - 1) := by ring
  rw [hfac] at hM2
  have hnot : ¬(ℓ : ℤ) ∣ M - 1 := by
    intro hdvd
    have h0 : ((M - 1 : ℤ) : ZMod ℓ) = 0 :=
      (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr hdvd
    push_cast at h0
    rw [hMneg] at h0
    have h2 : (2 : ZMod ℓ) = 0 := by linear_combination -h0
    have h2' : ((2 : ℕ) : ZMod ℓ) = 0 := by exact_mod_cast h2
    have hdvd2 : ℓ ∣ 2 := (ZMod.natCast_eq_zero_iff 2 ℓ).mp h2'
    have hle := Nat.le_of_dvd (by norm_num) hdvd2
    omega
  have hcop : IsCoprime (((ℓ ^ i : ℕ)) : ℤ) (M - 1) :=
    isCoprime_prime_pow_of_not_dvd ℓ hℓ (M - 1) i hnot
  exact hcop.dvd_of_dvd_mul_right hM2

private theorem period_eq_restricted_of_p_modeq_two
    (params : LucasSequenceParams) (ℓ : ℕ)
    (hℓ : ℓ.Prime) (hℓ2 : 2 < ℓ) (hq : params.q = 1)
    (hP : params.p ≡ 2 [ZMOD ℓ]) (i : ℕ) (hi : 1 ≤ i) :
    lucasUPeriod params (ℓ ^ i) = lucasURestrictedPeriod params (ℓ ^ i) := by
  have hfact : Fact ℓ.Prime := ⟨hℓ⟩
  have hmpos : 0 < ℓ ^ i := Nat.pow_pos hℓ.pos
  have hcopQ : IsCoprime ((ℓ ^ i : ℕ) : ℤ) params.q := by
    rw [hq]
    exact isCoprime_one_right
  obtain ⟨hπpos, hρpos, hπper, hρper⟩ :=
    lucasUPeriod_isPeriod_of_secondOrder params (ℓ ^ i) hmpos hcopQ _
      (lucasU_add_two params)
  have hUρ : ((ℓ ^ i : ℕ) : ℤ) ∣ lucasU params (lucasURestrictedPeriod params (ℓ ^ i)) := by
    simpa only [Nat.zero_add, lucasU_zero, mul_zero, Int.modEq_zero_iff_dvd] using hρper 0
  have hM2 : ((ℓ ^ i : ℕ) : ℤ) ∣
      (lucasU params (lucasURestrictedPeriod params (ℓ ^ i) + 1)) ^ 2 - 1 := by
    have hcass := lucasU_cassini params (lucasURestrictedPeriod params (ℓ ^ i))
    rw [hq] at hcass
    simp only [one_pow] at hcass
    have hdecomp : (lucasU params (lucasURestrictedPeriod params (ℓ ^ i) + 1)) ^ 2 - 1 =
        lucasU params (lucasURestrictedPeriod params (ℓ ^ i)) *
          lucasU params (lucasURestrictedPeriod params (ℓ ^ i) + 2) := by
      linear_combination hcass
    rw [hdecomp]
    exact dvd_mul_of_dvd_left hUρ _
  have hℓm : ℓ ∣ ℓ ^ i := by
    have h := pow_dvd_pow ℓ hi
    rwa [pow_one] at h
  have hUρℓ : (ℓ : ℤ) ∣ lucasU params (lucasURestrictedPeriod params (ℓ ^ i)) :=
    dvd_trans (by exact_mod_cast hℓm) hUρ
  have hUρ0 : (lucasU params (lucasURestrictedPeriod params (ℓ ^ i)) : ZMod ℓ) = 0 :=
    (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr hUρℓ
  have hform := lucasU_cast_eq_cast_of_p_modeq_two params ℓ hP hq
  have hρ0 : (lucasURestrictedPeriod params (ℓ ^ i) : ZMod ℓ) = 0 := by
    rw [← hform (lucasURestrictedPeriod params (ℓ ^ i))]
    exact hUρ0
  have hM1 : (lucasU params (lucasURestrictedPeriod params (ℓ ^ i) + 1) : ZMod ℓ) = 1 := by
    rw [hform (lucasURestrictedPeriod params (ℓ ^ i) + 1)]
    have hcast : ((((lucasURestrictedPeriod params (ℓ ^ i) + 1 : ℕ))) : ZMod ℓ) =
        (lucasURestrictedPeriod params (ℓ ^ i) : ZMod ℓ) + 1 := by
      push_cast
      ring
    rw [hcast, hρ0, zero_add]
  have hdvdM : ((ℓ ^ i : ℕ) : ℤ) ∣
      lucasU params (lucasURestrictedPeriod params (ℓ ^ i) + 1) - 1 :=
    dvd_sub_one_of_sq_sub_one_of_modeq_one ℓ hℓ hℓ2 i
      (lucasU params (lucasURestrictedPeriod params (ℓ ^ i) + 1)) hM2 hM1
  have hπρ : lucasUPeriod params (ℓ ^ i) ∣ lucasURestrictedPeriod params (ℓ ^ i) :=
    (lucasUPeriod_dvd_iff params _ _).mpr ⟨hUρ, hdvdM⟩
  have hπzero : ((ℓ ^ i : ℕ) : ℤ) ∣ lucasU params (lucasUPeriod params (ℓ ^ i)) :=
    ((lucasUPeriod_dvd_iff params _ _).mp dvd_rfl).1
  have hπone : ((ℓ ^ i : ℕ) : ℤ) ∣ lucasU params (lucasUPeriod params (ℓ ^ i) + 1) - 1 :=
    ((lucasUPeriod_dvd_iff params _ _).mp dvd_rfl).2
  have hρπ : lucasURestrictedPeriod params (ℓ ^ i) ≤ lucasUPeriod params (ℓ ^ i) :=
    lucasURestrictedPeriod_le_of_return params _ _ hπpos hπzero
      (by simpa only [sub_add_cancel] using IsCoprime.add_one_left_of_dvd hπone)
  exact le_antisymm (Nat.le_of_dvd hρpos hπρ) hρπ

private theorem period_eq_two_mul_restricted_of_p_modeq_neg_two
    (params : LucasSequenceParams) (ℓ : ℕ)
    (hℓ : ℓ.Prime) (hℓ2 : 2 < ℓ) (hq : params.q = 1)
    (hP : params.p ≡ -2 [ZMOD ℓ]) (i : ℕ) (hi : 1 ≤ i) :
    lucasUPeriod params (ℓ ^ i) = 2 * lucasURestrictedPeriod params (ℓ ^ i) := by
  have hfact : Fact ℓ.Prime := ⟨hℓ⟩
  have hmpos : 0 < ℓ ^ i := Nat.pow_pos hℓ.pos
  have hcopQ : IsCoprime ((ℓ ^ i : ℕ) : ℤ) params.q := by
    rw [hq]
    exact isCoprime_one_right
  obtain ⟨hπpos, hρpos, hπper, hρper⟩ :=
    lucasUPeriod_isPeriod_of_secondOrder params (ℓ ^ i) hmpos hcopQ _
      (lucasU_add_two params)
  set ρ := lucasURestrictedPeriod params (ℓ ^ i) with hρdef
  have hUρ : ((ℓ ^ i : ℕ) : ℤ) ∣ lucasU params ρ := by
    simpa only [Nat.zero_add, lucasU_zero, mul_zero, Int.modEq_zero_iff_dvd] using hρper 0
  have hM2 : ((ℓ ^ i : ℕ) : ℤ) ∣ (lucasU params (ρ + 1)) ^ 2 - 1 := by
    have hcass := lucasU_cassini params ρ
    rw [hq] at hcass
    simp only [one_pow] at hcass
    have hdecomp : (lucasU params (ρ + 1)) ^ 2 - 1 =
        lucasU params ρ * lucasU params (ρ + 2) := by
      linear_combination hcass
    rw [hdecomp]
    exact dvd_mul_of_dvd_left hUρ _
  have hℓm : ℓ ∣ ℓ ^ i := by
    have h := pow_dvd_pow ℓ hi
    rwa [pow_one] at h
  have hUρℓ : (ℓ : ℤ) ∣ lucasU params ρ :=
    dvd_trans (by exact_mod_cast hℓm) hUρ
  have hUρ0 : (lucasU params ρ : ZMod ℓ) = 0 :=
    (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr hUρℓ
  have hformU := lucasU_cast_eq_of_p_modeq_neg_two params ℓ hP hq
  have hformV := lucasV_cast_eq_of_p_modeq_neg_two params ℓ hP hq
  have hneg1 : (-1 : ZMod ℓ) ≠ 0 := by
    intro hcon
    have h1 : (1 : ZMod ℓ) = 0 := neg_eq_zero.mp hcon
    have h1' : ((1 : ℕ) : ZMod ℓ) = 0 := by exact_mod_cast h1
    have hdvd : ℓ ∣ 1 := (ZMod.natCast_eq_zero_iff 1 ℓ).mp h1'
    have hle := Nat.le_of_dvd (by norm_num) hdvd
    omega
  have h2ne : (2 : ZMod ℓ) ≠ 0 := by
    intro hcon
    have hcon' : ((2 : ℕ) : ZMod ℓ) = 0 := by exact_mod_cast hcon
    have hdvd : ℓ ∣ 2 := (ZMod.natCast_eq_zero_iff 2 ℓ).mp hcon'
    have hle := Nat.le_of_dvd (by norm_num) hdvd
    omega
  have hρ0 : (ρ : ZMod ℓ) = 0 := by
    have h := hUρ0
    rw [hformU ρ] at h
    rcases mul_eq_zero.mp h with h0 | h0
    · exact h0
    · exact absurd h0 (pow_ne_zero _ hneg1)
  have hVne : ∀ k, (lucasV params k : ZMod ℓ) ≠ 0 := by
    intro k
    rw [hformV k]
    exact mul_ne_zero h2ne (pow_ne_zero _ hneg1)
  have hVnodvd : ∀ k, ¬(ℓ : ℤ) ∣ lucasV params k := by
    intro k hdvd
    exact hVne k ((ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr hdvd)
  have hρodd : Odd ρ := by
    rcases Nat.even_or_odd ρ with heven | hodd
    · exfalso
      obtain ⟨k, hk⟩ := heven
      have hkpos : 0 < k := by omega
      have hklt : k < ρ := by omega
      have hdouble := lucasU_two_mul_eq_lucasU_mul_lucasV params k
      rw [two_mul] at hdouble
      have hUρeq : lucasU params ρ = lucasU params k * lucasV params k := by
        rw [hk]
        exact hdouble
      have hUkV : ((ℓ ^ i : ℕ) : ℤ) ∣ lucasU params k * lucasV params k := by
        rw [← hUρeq]
        exact hUρ
      have hcopV : IsCoprime (((ℓ ^ i : ℕ)) : ℤ) (lucasV params k) :=
        isCoprime_prime_pow_of_not_dvd ℓ hℓ _ i (hVnodvd k)
      have hUk : ((ℓ ^ i : ℕ) : ℤ) ∣ lucasU params k :=
        hcopV.dvd_of_dvd_mul_right hUkV
      have hk0 : (k : ZMod ℓ) = 0 := by
        have hρ0' : ((((k + k : ℕ))) : ZMod ℓ) = 0 := by
          rw [← hk]
          exact hρ0
        have hpush : (k : ZMod ℓ) + (k : ZMod ℓ) = 0 := by
          have h := hρ0'
          push_cast at h
          exact h
        have hmul : (2 : ZMod ℓ) * (k : ZMod ℓ) = 0 := by linear_combination hpush
        rcases mul_eq_zero.mp hmul with h0 | h0
        · exact absurd h0 h2ne
        · exact h0
      have hUk1ne : (lucasU params (k + 1) : ZMod ℓ) ≠ 0 := by
        rw [hformU (k + 1)]
        have hcast : ((((k + 1 : ℕ))) : ZMod ℓ) = 1 := by
          have hc : ((((k + 1 : ℕ))) : ZMod ℓ) = (k : ZMod ℓ) + 1 := by
            push_cast
            ring
          rw [hc, hk0, zero_add]
        rw [hcast, one_mul]
        exact pow_ne_zero _ hneg1
      have hUk1nodvd : ¬(ℓ : ℤ) ∣ lucasU params (k + 1) := by
        intro hdvd
        exact hUk1ne ((ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr hdvd)
      have hcopk : IsCoprime (lucasU params (k + 1)) (((ℓ ^ i : ℕ)) : ℤ) :=
        (isCoprime_prime_pow_of_not_dvd ℓ hℓ _ i hUk1nodvd).symm
      have hρle : ρ ≤ k :=
        lucasURestrictedPeriod_le_of_return params _ _ hkpos hUk hcopk
      omega
    · exact hodd
  have hMneg : (lucasU params (ρ + 1) : ZMod ℓ) = -1 := by
    rw [hformU (ρ + 1)]
    have hcast : ((((ρ + 1 : ℕ))) : ZMod ℓ) = 1 := by
      have hc : ((((ρ + 1 : ℕ))) : ZMod ℓ) = (ρ : ZMod ℓ) + 1 := by
        push_cast
        ring
      rw [hc, hρ0, zero_add]
    have hodd : Odd (ρ + 1 + 1) := by
      obtain ⟨r, hr⟩ := hρodd
      exact ⟨r + 1, by omega⟩
    have hpow : (-1 : ZMod ℓ) ^ (ρ + 1 + 1) = -1 := hodd.neg_one_pow
    rw [hcast, hpow, one_mul]
  have hdvdMneg : ((ℓ ^ i : ℕ) : ℤ) ∣ lucasU params (ρ + 1) + 1 :=
    dvd_add_one_of_sq_sub_one_of_modeq_neg_one ℓ hℓ hℓ2 i
      (lucasU params (ρ + 1)) hM2 hMneg
  have hπ2ρ : lucasUPeriod params (ℓ ^ i) ∣ 2 * ρ := by
    apply (lucasUPeriod_dvd_iff params _ _).mpr
    constructor
    · rw [two_mul]
      have hdvd1 : ((ℓ ^ i : ℕ) : ℤ) ∣
          lucasU params (ρ + 1) * lucasU params ρ - lucasU params (ρ + ρ) :=
        Int.modEq_iff_dvd.mp (hρper ρ)
      have h2 : ((ℓ ^ i : ℕ) : ℤ) ∣ lucasU params (ρ + 1) * lucasU params ρ :=
        dvd_mul_of_dvd_right hUρ _
      have hsub := dvd_sub h2 hdvd1
      have heq : lucasU params (ρ + 1) * lucasU params ρ -
          (lucasU params (ρ + 1) * lucasU params ρ - lucasU params (ρ + ρ)) =
          lucasU params (ρ + ρ) := by ring
      rwa [heq] at hsub
    · have h := hρper (ρ + 1)
      rw [show (ρ + 1) + ρ = 2 * ρ + 1 by omega] at h
      have hdvd1 : ((ℓ ^ i : ℕ) : ℤ) ∣
          lucasU params (ρ + 1) * lucasU params (ρ + 1) - lucasU params (2 * ρ + 1) :=
        Int.modEq_iff_dvd.mp h
      have hdvd2 : ((ℓ ^ i : ℕ) : ℤ) ∣
          lucasU params (ρ + 1) * lucasU params (ρ + 1) - 1 := by
        have hsq : (lucasU params (ρ + 1)) ^ 2 =
            lucasU params (ρ + 1) * lucasU params (ρ + 1) := by ring
        rw [← hsq]
        exact hM2
      have hsub := dvd_sub hdvd2 hdvd1
      have heq : (lucasU params (ρ + 1) * lucasU params (ρ + 1) - 1) -
          (lucasU params (ρ + 1) * lucasU params (ρ + 1) - lucasU params (2 * ρ + 1)) =
          lucasU params (2 * ρ + 1) - 1 := by ring
      rwa [heq] at hsub
  have hπzero : ((ℓ ^ i : ℕ) : ℤ) ∣ lucasU params (lucasUPeriod params (ℓ ^ i)) :=
    ((lucasUPeriod_dvd_iff params _ _).mp dvd_rfl).1
  have hπone : ((ℓ ^ i : ℕ) : ℤ) ∣ lucasU params (lucasUPeriod params (ℓ ^ i) + 1) - 1 :=
    ((lucasUPeriod_dvd_iff params _ _).mp dvd_rfl).2
  have hρπ : ρ ≤ lucasUPeriod params (ℓ ^ i) :=
    lucasURestrictedPeriod_le_of_return params _ _ hπpos hπzero
      (by simpa only [sub_add_cancel] using IsCoprime.add_one_left_of_dvd hπone)
  have hπne : lucasUPeriod params (ℓ ^ i) ≠ ρ := by
    intro hcon
    have h1 : ((ℓ ^ i : ℕ) : ℤ) ∣ lucasU params (ρ + 1) - 1 := by
      rw [← hcon]
      exact hπone
    have hdiv2 : ((ℓ ^ i : ℕ) : ℤ) ∣ 2 := by
      have hsub := dvd_sub hdvdMneg h1
      have heq : (lucasU params (ρ + 1) + 1) - (lucasU params (ρ + 1) - 1) = 2 := by
        ring
      rwa [heq] at hsub
    have hm3 : 3 ≤ ℓ ^ i := by
      calc 3 ≤ ℓ := by omega
        _ = ℓ ^ 1 := (pow_one ℓ).symm
        _ ≤ ℓ ^ i := Nat.pow_le_pow_right (by omega) hi
    have hdiv2' : (((ℓ ^ i : ℕ)) : ℤ) ∣ (((2 : ℕ)) : ℤ) := by exact_mod_cast hdiv2
    have hnat : ℓ ^ i ∣ 2 := Int.natCast_dvd_natCast.mp hdiv2'
    have hle : ℓ ^ i ≤ 2 := Nat.le_of_dvd (by norm_num) hnat
    omega
  obtain ⟨k, hk⟩ := hπ2ρ
  have hk2 : k ≤ 2 := by
    have hle : lucasUPeriod params (ℓ ^ i) * k ≤ lucasUPeriod params (ℓ ^ i) * 2 := by
      rw [← hk]
      omega
    exact Nat.le_of_mul_le_mul_left hle hπpos
  have hkpos : 0 < k := by
    by_contra hcon
    have hk0 : k = 0 := by omega
    rw [hk0, mul_zero] at hk
    omega
  have hk12 : k = 1 ∨ k = 2 := by omega
  rcases hk12 with rfl | rfl
  · omega
  · omega

/-- **Primes dividing the discriminant when $Q = \pm 1$.** Let $U = U(P, Q)$ be a Lucas sequence
and let $\ell$ be a prime dividing its discriminant $D = P^2 - 4Q$. Write $\pi_U(m)$ and
$\rho_U(m)$ for the least period and the least restricted period of $U$ modulo $m$. If $Q = -1$,
then $\ell = 2$ or $\ell \equiv 1 \pmod 4$. If $Q = 1$, then $P \equiv 2 \pmod \ell$ or
$P \equiv -2 \pmod \ell$; moreover, if $\ell > 2$ and $P \equiv 2 \pmod \ell$, then
$\pi_U(\ell^i) = \rho_U(\ell^i)$ for every $i \ge 1$, and if $\ell > 2$ and
$P \equiv -2 \pmod \ell$, then $\pi_U(\ell^i) = 2 \rho_U(\ell^i)$ for every $i \ge 1$.

In the paper's notation $W(n + 2) = a W(n + 1) + b W(n)$ one has $a = P$ and $b = -Q$. The
restriction to $\ell > 2$ in the case $P \equiv 2 \pmod \ell$ is needed: for $(P, Q) = (4, 1)$
one has $D = 12$ and $P \equiv 2 \pmod 2$, but $\pi_U(4) = 4$ and $\rho_U(4) = 2$.

Source: Michal Křížek and Lawrence Somer, *Period Lengths Modulo n and Average of Terms of
Second Order Linear Recurrences*, INTEGERS 24 (2024), Article A36, Theorem 3.2
(`integers-2024-A36-thm-3-2`). -/
public theorem lucasUPeriod_prime_dvd_discr (params : LucasSequenceParams) (ℓ : ℕ)
    (hℓ : ℓ.Prime) (hD : (ℓ : ℤ) ∣ params.p ^ 2 - 4 * params.q) :
    (params.q = -1 → ℓ = 2 ∨ ℓ % 4 = 1) ∧
    (params.q = 1 →
      (params.p ≡ 2 [ZMOD ℓ] ∨ params.p ≡ -2 [ZMOD ℓ]) ∧
      (params.p ≡ 2 [ZMOD ℓ] → 2 < ℓ → ∀ i, 1 ≤ i →
        lucasUPeriod params (ℓ ^ i) = lucasURestrictedPeriod params (ℓ ^ i)) ∧
      (params.p ≡ -2 [ZMOD ℓ] → 2 < ℓ → ∀ i, 1 ≤ i →
        lucasUPeriod params (ℓ ^ i) = 2 * lucasURestrictedPeriod params (ℓ ^ i))) := by
  constructor
  · exact eq_two_or_mod_four_eq_one_of_q_neg_one params ℓ hℓ hD
  · intro hq
    refine ⟨modeq_two_or_neg_two_of_q_one params ℓ hℓ hD hq, ?_, ?_⟩
    · intro hP hℓ2 i hi
      exact period_eq_restricted_of_p_modeq_two params ℓ hℓ hℓ2 hq hP i hi
    · intro hP hℓ2 i hi
      exact period_eq_two_mul_restricted_of_p_modeq_neg_two params ℓ hℓ hℓ2 hq hP i hi


end

end MetaMathlibExt
