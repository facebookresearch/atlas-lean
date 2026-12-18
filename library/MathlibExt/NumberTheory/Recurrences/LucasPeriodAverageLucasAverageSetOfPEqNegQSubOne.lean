/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.NumberTheory.Recurrences.LucasPeriodAverage
import Mathlib.Tactic.NormNum
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Ring.Periodic
import Mathlib.RingTheory.Int.Basic
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring
import MathlibExt.NumberTheory.Recurrences.LucasPeriodAverageTwoAdicSums

/-!
# Period and average sets when `P = -Q - 1`

This module defines the index-divisible set and proves the period and average-set statements
for nondegenerate Lucas pairs with `P = -Q - 1`. The first-order Lucas identity controls period
parity. Consecutive terms and antiperiodic blocks give integral averages, and the two-adic
sum theorems exclude nontrivial members of the average set when `P` is even.

## References

* Michal Křížek and Lawrence Somer, *Period Lengths Modulo n and Average of Terms of
  Second Order Linear Recurrences*, INTEGERS 24 (2024), Article A36, Theorem 2.27.
-/

namespace MetaMathlibExt

@[expose] public section

/-- **Index-divisible set of a Lucas sequence.** Let $U = U(P, Q)$ be the Lucas sequence with
integer parameters $P$ and $Q \ne 0$, given by $U_0 = 0$, $U_1 = 1$ and
$U_{k+2} = P U_{k+1} - Q U_k$ (the paper's $U(a, b)$ with $a = P$ and $b = -Q$). The set $T(U)$
consists of the positive integers $n$ with $\gcd(n, Q) = 1$ and $n \mid U_n$.

Source: Michal Křížek and Lawrence Somer, *Period Lengths Modulo n and Average of Terms of
Second Order Linear Recurrences*, INTEGERS 24 (2024), Article A36, Remark 2.2. -/
def lucasIndexDivisibleSet (params : LucasSequenceParams) : Set ℕ :=
  {n | 0 < n ∧ IsCoprime (n : ℤ) params.q ∧ (n : ℤ) ∣ lucasU params n}

private theorem neg_one_identity (params : LucasSequenceParams)
    (hp : params.p = -params.q - 1) (k : ℕ) :
    lucasU params (k + 1) + params.q * lucasU params k = (-1 : ℤ) ^ k := by
  induction k with
  | zero => simp [lucasU]
  | succ k ih =>
    rw [lucasU_add_two, hp, pow_succ]
    linear_combination -ih

private theorem lucas_mod_two (params : LucasSequenceParams)
    (hp : params.p % 2 = 0) (hq : params.q % 2 = 1) (k : ℕ) :
    lucasU params k % 2 = (k : ℤ) % 2 := by
  induction k using Nat.twoStepInduction with
  | zero => norm_num [lucasU]
  | one => norm_num [lucasU]
  | more k ih₀ ih₁ =>
    rw [lucasU_add_two]
    rw [Int.sub_emod, Int.mul_emod params.p _ 2, Int.mul_emod params.q _ 2,
      hp, hq, ih₀, ih₁]
    push_cast
    omega

private theorem period_even (params : LucasSequenceParams)
    (hp : params.p = -params.q - 1) (n : ℕ) (hn : 1 < n)
    (hc : IsCoprime (n : ℤ) params.q) : Even (lucasUPeriod params n) := by
  let r := lucasUPeriod params n
  obtain ⟨hzero, hone⟩ := (lucasUPeriod_dvd_iff params n r).mp (dvd_refl r)
  by_contra he
  have ho : Odd r := Nat.not_even_iff_odd.mp he
  have htwo : (n : ℤ) ∣ (-1 : ℤ) ^ r - 1 := by
    convert dvd_add hone (hzero.mul_left params.q) using 1
    rw [← neg_one_identity params hp r]
    ring
  rw [ho.neg_one_pow] at htwo
  have hndvd : (n : ℤ) ∣ 2 := by simpa using htwo.neg_right
  have hnle := Int.le_of_dvd (by norm_num : (0 : ℤ) < 2) hndvd
  have hn2 : n = 2 := by omega
  subst n
  have hq : params.q % 2 = 1 := by
    by_contra h
    have hqzero : params.q % 2 = 0 := by omega
    have hunit := hc.isUnit_of_dvd (Int.dvd_of_emod_eq_zero hqzero)
    have hu := Int.isUnit_iff.mp hunit
    norm_num at hu
  have hpzero : params.p % 2 = 0 := by omega
  have hrzero : lucasU params r % 2 = 0 := Int.emod_eq_zero_of_dvd hzero
  have hr := lucas_mod_two params hpzero hq r
  have heven : Even r := by rw [Nat.even_iff]; omega
  exact he heven

private theorem recurrence_formula (params : LucasSequenceParams)
    (hp : params.p = -params.q - 1) (w : ℕ → ℤ)
    (hw : ∀ k, w (k + 2) = params.p * w (k + 1) - params.q * w k) (k : ℕ) :
    w k = (-1 : ℤ) ^ k * w 0 + lucasU params k * (w 1 + w 0) := by
  induction k using Nat.twoStepInduction with
  | zero => simp [lucasU]
  | one => simp [lucasU]
  | more k ih₀ ih₁ =>
    rw [hw, ih₀, ih₁, lucasU_add_two, hp]
    simp only [pow_add, pow_one]
    ring

private theorem pair_sum_dvd (params : LucasSequenceParams)
    (hp : params.p = -params.q - 1) (d n : ℕ) (hd : (d : ℤ) ∣ params.q)
    (hn : Even n) (w : ℕ → ℤ)
    (hw : ∀ k, w (k + 2) = params.p * w (k + 1) - params.q * w k) :
    (d : ℤ) ∣ ∑ i ∈ Finset.Icc 1 n, w i := by
  obtain ⟨a, ha⟩ := hn
  have hsum (a : ℕ) : (d : ℤ) ∣ ∑ i ∈ Finset.Icc 1 (2 * a), w i := by
    induction a with
    | zero => simp
    | succ a ih =>
      rw [show 2 * (a + 1) = (2 * a + 1) + 1 by omega,
        Finset.sum_Icc_succ_top (by omega), Finset.sum_Icc_succ_top (by omega)]
      have hpair : w (2 * a + 1) + w (2 * a + 2) =
          -params.q * (w (2 * a) + w (2 * a + 1)) := by
        rw [hw, hp]
        ring
      rw [add_assoc, hpair]
      exact dvd_add ih (hd.neg_right.mul_right _)
  simpa only [ha, ← two_mul] using hsum a

private theorem odd_of_coprime_even (n : ℕ) (q : ℤ)
    (hc : IsCoprime (n : ℤ) q) (hq : Even q) : Odd n := by
  have hc₂ := hc.of_isCoprime_of_dvd_right hq.two_dvd
  have ho := Int.isCoprime_two_right.mp hc₂
  exact_mod_cast ho

private theorem recurrence_antiperiod (params : LucasSequenceParams)
    (hp : params.p = -params.q - 1) (t : ℕ) (ht : Odd t)
    (hu : (t : ℤ) ∣ lucasU params t) (w : ℕ → ℤ)
    (hw : ∀ k, w (k + 2) = params.p * w (k + 1) - params.q * w k) :
    Function.Antiperiodic (fun k => (w k : ZMod t)) t := by
  have hu₀ : (lucasU params t : ZMod t) = 0 :=
    (ZMod.intCast_zmod_eq_zero_iff_dvd _ t).mpr hu
  have hu₁ : (lucasU params (t + 1) : ZMod t) = -1 := by
    have h := congrArg (fun x : ℤ => (x : ZMod t)) (neg_one_identity params hp t)
    simpa only [Int.cast_add, Int.cast_mul, hu₀, mul_zero, add_zero, ht.neg_one_pow,
      Int.cast_neg, Int.cast_one] using h
  have hform (k : ℕ) := congrArg (fun x : ℤ => (x : ZMod t))
    (recurrence_formula params hp w hw k)
  have hbase₀ : (w t : ZMod t) = -(w 0 : ZMod t) := by
    simpa only [Int.cast_add, Int.cast_mul, ht.neg_one_pow, Int.cast_neg, Int.cast_one,
      hu₀, zero_mul, add_zero, neg_one_mul] using hform t
  have hbase₁ : (w (t + 1) : ZMod t) = -(w 1 : ZMod t) := by
    have he : Even (t + 1) := ht.add_odd (by decide : Odd 1)
    have h := hform (t + 1)
    simp only [Int.cast_add, Int.cast_mul, he.neg_one_pow,
      hu₁, one_mul, neg_one_mul] at h
    linear_combination h
  intro k
  change (w (k + t) : ZMod t) = -(w k : ZMod t)
  induction k using Nat.twoStepInduction with
  | zero => simpa using hbase₀
  | one => simpa [Nat.add_comm] using hbase₁
  | more k ih₀ ih₁ =>
    have hrec (j : ℕ) : (w (j + 2) : ZMod t) =
        (params.p : ZMod t) * w (j + 1) - (params.q : ZMod t) * w j := by
      simp only [hw j, Int.cast_sub, Int.cast_mul]
    rw [show k + 2 + t = (k + t) + 2 by omega, hrec, hrec,
      show k + t + 1 = k + 1 + t by omega, ih₀, ih₁]
    ring

private theorem antiperiod_sum (t m : ℕ) (hm : Even m) (w : ℕ → ℤ)
    (hw : Function.Antiperiodic (fun k => (w k : ZMod t)) t) :
    (t : ℤ) ∣ ∑ i ∈ Finset.Icc 1 (m * t), w i := by
  have hrange (n : ℕ) : (∑ i ∈ Finset.range n, w (i + 1)) =
      ∑ i ∈ Finset.Icc 1 n, w i := by
    induction n with
    | zero => simp
    | succ n ih => rw [Finset.sum_range_succ, Finset.sum_Icc_succ_top (by omega), ih]
  obtain ⟨a, ha⟩ := hm
  have hsum (a : ℕ) : ∑ i ∈ Finset.range (2 * a * t), (w (i + 1) : ZMod t) = 0 := by
    induction a with
    | zero => simp
    | succ a ih =>
      rw [show 2 * (a + 1) * t = 2 * a * t + t + t by ring,
        Finset.sum_range_add, Finset.sum_range_add, ih]
      have hneg : (∑ i ∈ Finset.range t, (w (2 * a * t + t + i + 1) : ZMod t)) =
          -(∑ i ∈ Finset.range t, (w (2 * a * t + i + 1) : ZMod t)) := by
        rw [← Finset.sum_neg_distrib]
        apply Finset.sum_congr rfl
        intro i _
        rw [show 2 * a * t + t + i + 1 = (2 * a * t + i + 1) + t by omega]
        exact hw _
      rw [hneg]
      simp
  apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ t).mp
  rw [← hrange]
  push_cast
  simpa only [ha, ← two_mul] using hsum a

private theorem sum_odd_of_even_p (params : LucasSequenceParams)
    (hnd : IsNondegenerateLucasPair params.p params.q) (hp : params.p = -params.q - 1)
    (he : Even params.p) (n : ℕ) (hn : 0 < n)
    (hs : (n : ℤ) ∣ ∑ i ∈ Finset.Icc 1 n, lucasU params i) : Odd n := by
  have hp₂ := Int.even_iff.mp he
  have hp₄ : params.p % 4 = 0 ∨ params.p % 4 = 2 := by omega
  rcases hp₄ with hzero | htwo
  · have hpmod : params.p ≡ 0 [ZMOD 4] := by change params.p % 4 = 0 % 4; omega
    have hqmod : -params.q ≡ 1 [ZMOD 4] := by change (-params.q) % 4 = 1 % 4; omega
    exact (lucasU_sum_not_dvd_of_p_zero_mod_four params hnd hpmod hqmod).2.2 n hn hs
  · have hpmod : params.p ≡ 2 [ZMOD 4] := by change params.p % 4 = 2 % 4; omega
    have hqmod : -params.q ≡ -1 [ZMOD 4] := by change (-params.q) % 4 = -1 % 4; omega
    exact (lucasU_sum_not_dvd_of_p_two_mod_four params hnd hpmod hqmod).2.2 n hn hs

/-- **Period and average sets when $P = -Q - 1$.** Let $P$ and $Q \ne 0$ be integers forming a
nondegenerate Lucas pair with $P = -Q - 1$, so that the roots of $x^2 - Px + Q$ are $-Q$ and $-1$,
and let $U$ be the Lucas sequence given by $U_0 = 0$, $U_1 = 1$ and
$U_{k+2} = P U_{k+1} - Q U_k$. Write $\pi_U(n)$ for the period of $U$ modulo $n$, $S(U)$ for the
set of positive integers $n$ coprime to $Q$ with $\pi_U(n) \mid n$, $S'(U)$ for the set of
$n \in S(U)$ with $n \mid U_1 + \dots + U_n$, and $T(U)$ for the set of positive integers $n$
coprime to $Q$ with $n \mid U_n$. Say that a natural number $x$ has integral averages if
$x \mid w_1 + \dots + w_x$ for every integer sequence $(w_k)_{k \ge 0}$ with
$w_{k+2} = P w_{k+1} - Q w_k$ for all $k$. Then $\pi_U(n)$ is even for every $n > 1$ coprime to
$Q$; if $Q$ is even, every even natural number $n$ dividing $Q$ has integral averages; if $P$ is
even, then $n \nmid U_1 + \dots + U_n$ for every $n > 1$ in $S(U)$, and $S'(U) = \{1\}$; and if
$P$ is odd, then $S(U) = \{1\}$, $Q$ is even, and for every even $m$ dividing $Q$ and every
$t \in T(U)$, $t$ is odd and $mt$ has integral averages.

In the paper's notation $a = P$ and $b = -Q$, so the hypothesis is $a = b - 1$; the paper's
conditions $a \ne 0, -1, -2$ follow from nondegeneracy.

Source: Michal Křížek and Lawrence Somer, *Period Lengths Modulo n and Average of Terms of
Second Order Linear Recurrences*, INTEGERS 24 (2024), Article A36, Theorem 2.27
(`integers-2024-A36-thm-2-27`). -/
public theorem lucasAverageSet_of_p_eq_neg_q_sub_one (params : LucasSequenceParams)
    (hnd : IsNondegenerateLucasPair params.p params.q) (hp : params.p = -params.q - 1) :
    (∀ n : ℕ, 1 < n → IsCoprime (n : ℤ) params.q → Even (lucasUPeriod params n)) ∧
    (Even params.q → ∀ n : ℕ, (n : ℤ) ∣ params.q → Even n → lucasAllAveragesIntegral params n) ∧
    (Even params.p → ∀ n : ℕ, 1 < n → n ∈ lucasPeriodSet params →
      ¬ (n : ℤ) ∣ ∑ i ∈ Finset.Icc 1 n, lucasU params i) ∧
    (Even params.p → lucasAverageSet params = {1}) ∧
    (Odd params.p → lucasPeriodSet params = {1}) ∧
    (Odd params.p → Even params.q ∧ ∀ m t : ℕ, Even m → (m : ℤ) ∣ params.q →
      t ∈ lucasIndexDivisibleSet params → Odd t ∧ lucasAllAveragesIntegral params (m * t))
    := by
  have hperiod := period_even params hp
  have hqeven (ho : Odd params.p) : Even params.q := by
    have hp₂ := Int.odd_iff.mp ho
    rw [Int.even_iff]
    omega
  have hnondiv (he : Even params.p) (n : ℕ) (hn : 1 < n)
      (hmem : n ∈ lucasPeriodSet params) :
      ¬ (n : ℤ) ∣ ∑ i ∈ Finset.Icc 1 n, lucasU params i := by
    intro hs
    have hnEven := (hperiod n hn hmem.2.1).trans_dvd hmem.2.2
    exact (Nat.not_even_iff_odd.mpr
      (sum_odd_of_even_p params hnd hp he n hmem.1 hs)) hnEven
  have hone : 1 ∈ lucasPeriodSet params := by
    refine ⟨by decide, isCoprime_one_left, ?_⟩
    exact (lucasUPeriod_dvd_iff params 1 1).mpr ⟨one_dvd _, one_dvd _⟩
  refine ⟨hperiod, ?_, hnondiv, ?_, ?_, ?_⟩
  · intro _ n hn he w hw
    exact pair_sum_dvd params hp n n hn he w hw
  · intro he
    ext n
    simp only [Set.mem_singleton_iff]
    constructor
    · intro hmem
      by_contra hn
      have hnpos := hmem.1.1
      exact hnondiv he n (by omega) hmem.1 hmem.2
    · rintro rfl
      exact ⟨hone, one_dvd _⟩
  · intro ho
    ext n
    simp only [Set.mem_singleton_iff]
    constructor
    · intro hmem
      by_contra hn
      have hnpos := hmem.1
      have hnEven := (hperiod n (by omega) hmem.2.1).trans_dvd hmem.2.2
      exact (Nat.not_even_iff_odd.mpr
        (odd_of_coprime_even n params.q hmem.2.1 (hqeven ho))) hnEven
    · rintro rfl
      exact hone
  · intro ho
    refine ⟨hqeven ho, ?_⟩
    intro m t hm hmq ht
    have hto := odd_of_coprime_even t params.q ht.2.1 (hqeven ho)
    refine ⟨hto, ?_⟩
    intro w hw
    have hmdiv := pair_sum_dvd params hp m (m * t) hmq (hm.mul_right t) w hw
    have htdiv := antiperiod_sum t m hm w
      (recurrence_antiperiod params hp t hto ht.2.2 w hw)
    have hcop : IsCoprime (m : ℤ) (t : ℤ) :=
      (ht.2.1.of_isCoprime_of_dvd_right hmq).symm
    simpa only [Nat.cast_mul] using hcop.mul_dvd hmdiv htdiv

end

end MetaMathlibExt
