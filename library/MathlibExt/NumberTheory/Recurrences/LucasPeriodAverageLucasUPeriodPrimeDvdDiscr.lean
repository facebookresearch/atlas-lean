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

/-- Two is nonzero modulo an odd prime. -/
private theorem two_ne_zero_of_two_lt
    (ℓ : ℕ) (hℓ : ℓ.Prime) (hℓ2 : 2 < ℓ) : (2 : ZMod ℓ) ≠ 0 := by
  have : Fact ℓ.Prime := ⟨hℓ⟩
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  exact_mod_cast ZMod.prime_ne_zero ℓ 2 hℓ2.ne'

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
    have h2ne := two_ne_zero_of_two_lt ℓ hℓ hℓ2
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

/-- If `Q = 1` and `P ≡ 2c` with `c ^ 2 = 1` modulo `ℓ`, then `U_n ≡ n c ^ (n + 1)`. -/
private theorem lucasU_cast_eq_mul_pow
    (params : LucasSequenceParams) (ℓ : ℕ) (c : ZMod ℓ) (hc : c ^ 2 = 1)
    (hP : (params.p : ZMod ℓ) = 2 * c) (hq : params.q = 1) :
    ∀ n, (lucasU params n : ZMod ℓ) = (n : ZMod ℓ) * c ^ (n + 1) := by
  intro n
  induction n using Nat.twoStepInduction with
  | zero => simp [lucasU]
  | one => simp [lucasU, hc]
  | more n ih0 ih1 =>
    rw [lucasU_add_two params n]
    push_cast
    rw [hP, hq, ih0, ih1]
    push_cast
    linear_combination (n : ZMod ℓ) * c ^ (n + 1) * hc

/-- If `Q = 1` and `P ≡ -2` modulo `ℓ`, then `V_n ≡ 2 (-1) ^ n`. -/
private theorem lucasV_cast_eq_two_mul_neg_one_pow
    (params : LucasSequenceParams) (ℓ : ℕ)
    (hP : (params.p : ZMod ℓ) = 2 * -1) (hq : params.q = 1) :
    ∀ n, (lucasV params n : ZMod ℓ) = 2 * (-1 : ZMod ℓ) ^ n := by
  intro n
  induction n using Nat.twoStepInduction with
  | zero => simp [lucasV]
  | one => simpa [lucasV] using hP
  | more n ih0 ih1 =>
    rw [show lucasV params (n + 2) =
      params.p * lucasV params (n + 1) - params.q * lucasV params n from rfl]
    push_cast
    rw [hP, hq, ih0, ih1]
    push_cast
    ring

/-- If `Q = 1`, `P ≡ 2c` with `c ^ 2 = 1` modulo `ℓ`, and `ℓ ^ i ∣ U_n` with `i ≥ 1`, then
`ℓ ∣ n` and `U_{n+1} ≡ c ^ n` modulo `ℓ`. -/
private theorem cast_eq_zero_and_lucasU_succ_of_prime_pow_dvd
    (params : LucasSequenceParams) (ℓ : ℕ) [Fact ℓ.Prime] (c : ZMod ℓ) (hc : c ^ 2 = 1)
    (hP : (params.p : ZMod ℓ) = 2 * c) (hq : params.q = 1) {i n : ℕ} (hi : 1 ≤ i)
    (hn : ((ℓ ^ i : ℕ) : ℤ) ∣ lucasU params n) :
    (n : ZMod ℓ) = 0 ∧ (lucasU params (n + 1) : ZMod ℓ) = c ^ n := by
  have hform := lucasU_cast_eq_mul_pow params ℓ c hc hP hq
  have hc0 : c ≠ 0 := by
    rintro rfl
    simp at hc
  have hU : (lucasU params n : ZMod ℓ) = 0 := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr
    (dvd_trans (by exact_mod_cast dvd_pow_self ℓ (by omega : i ≠ 0)) hn)
  rw [hform n] at hU
  have hn0 := (mul_eq_zero.mp hU).resolve_right (pow_ne_zero _ hc0)
  refine ⟨hn0, ?_⟩
  rw [hform (n + 1), Nat.cast_succ, hn0]
  linear_combination c ^ n * hc

/-- An integer that is nonzero modulo a prime is coprime to every power of that prime. -/
private theorem isCoprime_prime_pow_of_cast_ne_zero
    (ℓ : ℕ) (hℓ : ℓ.Prime) (x : ℤ) (i : ℕ)
    (hx : (x : ZMod ℓ) ≠ 0) : IsCoprime ((ℓ ^ i : ℕ) : ℤ) x := by
  rw [Nat.cast_pow]
  exact ((Nat.prime_iff_prime_int.mp hℓ).coprime_iff_not_dvd.mpr
    fun h => hx ((ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr h)).pow_left

private theorem dvd_sub_one_of_sq_sub_one_of_modeq_one
    (ℓ : ℕ) (hℓ : ℓ.Prime) (hℓ2 : 2 < ℓ) (i : ℕ) (M : ℤ)
    (hM2 : (((ℓ ^ i : ℕ)) : ℤ) ∣ M ^ 2 - 1)
    (hM1 : (M : ZMod ℓ) = 1) : (((ℓ ^ i : ℕ)) : ℤ) ∣ M - 1 := by
  have hfac : M ^ 2 - 1 = (M - 1) * (M + 1) := by ring
  rw [hfac] at hM2
  refine (isCoprime_prime_pow_of_cast_ne_zero ℓ hℓ (M + 1) i ?_).dvd_of_dvd_mul_right hM2
  push_cast
  rw [hM1, one_add_one_eq_two]
  exact two_ne_zero_of_two_lt ℓ hℓ hℓ2

/-- If `Q = 1` and `m > 0`, the restricted period `ρ` is positive and at most the period,
`m ∣ U_ρ`, and `m ∣ U_{ρ+1} ^ 2 - 1`. -/
private theorem restrictedPeriod_basic_of_q_one
    (params : LucasSequenceParams) (m : ℕ) (hm : 0 < m) (hq : params.q = 1) :
    0 < lucasURestrictedPeriod params m ∧
    lucasURestrictedPeriod params m ≤ lucasUPeriod params m ∧
    (m : ℤ) ∣ lucasU params (lucasURestrictedPeriod params m) ∧
    (m : ℤ) ∣ lucasU params (lucasURestrictedPeriod params m + 1) ^ 2 - 1 := by
  obtain ⟨hπpos, hρpos, -, hρper⟩ :=
    lucasUPeriod_isPeriod_of_secondOrder params m hm (hq ▸ isCoprime_one_right) _
      (lucasU_add_two params)
  have hUρ : (m : ℤ) ∣ lucasU params (lucasURestrictedPeriod params m) := by
    simpa only [Nat.zero_add, lucasU_zero, mul_zero, Int.modEq_zero_iff_dvd] using hρper 0
  obtain ⟨hπzero, hπone⟩ := (lucasUPeriod_dvd_iff params m _).mp dvd_rfl
  refine ⟨hρpos, lucasURestrictedPeriod_le_of_return params _ _ hπpos hπzero
    (by simpa only [sub_add_cancel] using IsCoprime.add_one_left_of_dvd hπone), hUρ, ?_⟩
  have hcass := lucasU_cassini params (lucasURestrictedPeriod params m)
  rw [hq, one_pow] at hcass
  have hdecomp : lucasU params (lucasURestrictedPeriod params m + 1) ^ 2 - 1 =
      lucasU params (lucasURestrictedPeriod params m) *
        lucasU params (lucasURestrictedPeriod params m + 2) := by
    linear_combination hcass
  rw [hdecomp]
  exact dvd_mul_of_dvd_left hUρ _

private theorem period_eq_restricted_of_p_modeq_two
    (params : LucasSequenceParams) (ℓ : ℕ)
    (hℓ : ℓ.Prime) (hℓ2 : 2 < ℓ) (hq : params.q = 1)
    (hP : params.p ≡ 2 [ZMOD ℓ]) (i : ℕ) (hi : 1 ≤ i) :
    lucasUPeriod params (ℓ ^ i) = lucasURestrictedPeriod params (ℓ ^ i) := by
  have hfact : Fact ℓ.Prime := ⟨hℓ⟩
  have hPcast : (params.p : ZMod ℓ) = 2 * 1 := by
    simpa using (ZMod.intCast_eq_intCast_iff _ _ _).mpr hP
  obtain ⟨hρpos, hρπ, hUρ, hM2⟩ :=
    restrictedPeriod_basic_of_q_one params (ℓ ^ i) (Nat.pow_pos hℓ.pos) hq
  have hM1 := (cast_eq_zero_and_lucasU_succ_of_prime_pow_dvd params ℓ 1 (one_pow 2)
    hPcast hq hi hUρ).2
  rw [one_pow] at hM1
  have hπρ : lucasUPeriod params (ℓ ^ i) ∣ lucasURestrictedPeriod params (ℓ ^ i) :=
    (lucasUPeriod_dvd_iff params _ _).mpr
      ⟨hUρ, dvd_sub_one_of_sq_sub_one_of_modeq_one ℓ hℓ hℓ2 i _ hM2 hM1⟩
  exact le_antisymm (Nat.le_of_dvd hρpos hπρ) hρπ

private theorem period_eq_two_mul_restricted_of_p_modeq_neg_two
    (params : LucasSequenceParams) (ℓ : ℕ)
    (hℓ : ℓ.Prime) (hℓ2 : 2 < ℓ) (hq : params.q = 1)
    (hP : params.p ≡ -2 [ZMOD ℓ]) (i : ℕ) (hi : 1 ≤ i) :
    lucasUPeriod params (ℓ ^ i) = 2 * lucasURestrictedPeriod params (ℓ ^ i) := by
  have hfact : Fact ℓ.Prime := ⟨hℓ⟩
  have hPcast : (params.p : ZMod ℓ) = 2 * -1 := by
    simpa using (ZMod.intCast_eq_intCast_iff _ _ _).mpr hP
  have hmpos : 0 < ℓ ^ i := Nat.pow_pos hℓ.pos
  have hρper := (lucasUPeriod_isPeriod_of_secondOrder params (ℓ ^ i) hmpos
    (hq ▸ isCoprime_one_right) _ (lucasU_add_two params)).2.2.2
  obtain ⟨hρpos, hρπ, hUρ, hM2⟩ := restrictedPeriod_basic_of_q_one params (ℓ ^ i) hmpos hq
  set ρ := lucasURestrictedPeriod params (ℓ ^ i) with hρdef
  have hzero {n : ℕ} (hn : ((ℓ ^ i : ℕ) : ℤ) ∣ lucasU params n) :=
    cast_eq_zero_and_lucasU_succ_of_prime_pow_dvd params ℓ (-1) neg_one_sq hPcast hq hi hn
  have hneg1 : (-1 : ZMod ℓ) ≠ 0 := neg_ne_zero.mpr one_ne_zero
  have hρodd : Odd ρ := by
    rcases Nat.even_or_odd ρ with heven | hodd
    · exfalso
      obtain ⟨k, hk⟩ := heven
      have hkpos : 0 < k := by omega
      have hUkV : ((ℓ ^ i : ℕ) : ℤ) ∣ lucasU params k * lucasV params k := by
        rw [← lucasU_two_mul_eq_lucasU_mul_lucasV params k, two_mul, ← hk]
        exact hUρ
      have hUk : ((ℓ ^ i : ℕ) : ℤ) ∣ lucasU params k := by
        refine (isCoprime_prime_pow_of_cast_ne_zero ℓ hℓ _ i ?_).dvd_of_dvd_mul_right hUkV
        rw [lucasV_cast_eq_two_mul_neg_one_pow params ℓ hPcast hq k]
        exact mul_ne_zero (two_ne_zero_of_two_lt ℓ hℓ hℓ2) (pow_ne_zero _ hneg1)
      have hcopk : IsCoprime (lucasU params (k + 1)) ((ℓ ^ i : ℕ) : ℤ) := by
        refine (isCoprime_prime_pow_of_cast_ne_zero ℓ hℓ _ i ?_).symm
        rw [(hzero hUk).2]
        exact pow_ne_zero _ hneg1
      have hρle : ρ ≤ k :=
        lucasURestrictedPeriod_le_of_return params _ _ hkpos hUk hcopk
      omega
    · exact hodd
  have hdvdMneg : ((ℓ ^ i : ℕ) : ℤ) ∣ lucasU params (ρ + 1) + 1 := by
    have h := dvd_sub_one_of_sq_sub_one_of_modeq_one ℓ hℓ hℓ2 i (-lucasU params (ρ + 1))
      (by rwa [neg_sq]) (by rw [Int.cast_neg, (hzero hUρ).2, hρodd.neg_one_pow, neg_neg])
    rwa [← neg_add', dvd_neg] at h
  have hπ2ρ : lucasUPeriod params (ℓ ^ i) ∣ 2 * ρ := by
    apply (lucasUPeriod_dvd_iff params _ _).mpr
    constructor
    · rw [lucasU_two_mul_eq_lucasU_mul_lucasV]
      exact dvd_mul_of_dvd_left hUρ _
    · have h := hρper (ρ + 1)
      rw [show (ρ + 1) + ρ = 2 * ρ + 1 by omega] at h
      convert dvd_sub hM2 h.dvd using 1
      ring
  have hπne : lucasUPeriod params (ℓ ^ i) ≠ ρ := by
    intro hcon
    have h1 := ((lucasUPeriod_dvd_iff params (ℓ ^ i) _).mp dvd_rfl).2
    rw [hcon] at h1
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
    exact Nat.le_of_mul_le_mul_left hle (hρpos.trans_le hρπ)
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
