/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.NumberTheory.LucasSequence
public import MathlibExt.NumberTheory.Recurrences.DegenerateSecondOrder
public import MathlibExt.NumberTheory.Recurrences.LucasPeriodAverage
public import MathlibExt.NumberTheory.Recurrences.NondegenerateLucasPair
public import Mathlib.Algebra.BigOperators.Intervals
public import Mathlib.Algebra.GCDMonoid.Finset
public import Mathlib.Data.Int.GCD
public import Mathlib.Data.ZMod.Basic
public import Mathlib.Dynamics.PeriodicPts.Defs
public import Mathlib.GroupTheory.OrderOfElement
public import Mathlib.NumberTheory.LegendreSymbol.JacobiSymbol
public import Mathlib.NumberTheory.Padics.PadicVal.Defs
public import Mathlib.RingTheory.Coprime.Basic
public import Mathlib.Tactic.IntervalCases
public import Mathlib.Tactic.NormNum
public import MathlibExt.NumberTheory.Recurrences.LucasPeriodAverageDegenerateSecondOrderSums
public import MathlibExt.NumberTheory.Recurrences.LucasPeriodAverageLucasUSumDvdIffOfPEqOne
public import MathlibExt.NumberTheory.Recurrences.LucasDoublingDivisibility
public import MathlibExt.NumberTheory.Recurrences.LucasPeriodAverageTwoAdicSums
public import MathlibExt.NumberTheory.Recurrences.LucasPeriodAverageThree
public import MathlibExt.NumberTheory.Recurrences.LucasPeriodPowersOfTwo
public import MathlibExt.NumberTheory.Recurrences.LucasPeriodAverageSignedGeometric
public import MathlibExt.NumberTheory.Recurrences.LucasPeriodAverageTwoAdicPeriodFour
public import MathlibExt.NumberTheory.Recurrences.LucasPeriodAverageLucasUPeriodOfQEqOne
public import MathlibExt.NumberTheory.Recurrences.LucasPeriodAverageIsLeastLucasAverageSetOfFourDvd
public import MathlibExt.NumberTheory.Recurrences.LucasPeriodAverageLucasAverageSetOfPEqNegQSubOne
public import MathlibExt.NumberTheory.Recurrences.LucasPeriodAverageLucasUPeriodPrimeDvdDiscr
public import MathlibExt.NumberTheory.Recurrences.LucasPeriodAverageLucasAverageSetTwoPowOfPTwoModFour
public import MathlibExt.NumberTheory.Recurrences.LucasPeriodAverageMemLucasPeriodSetOfTwoThreeSmooth
public import MathlibExt.NumberTheory.Recurrences.LucasPeriodAverageLucasAllAveragesIntegralOfDvdQ
public import MathlibExt.NumberTheory.Recurrences.LucasPeriodAverageLucasPeriodSetIsLeastOfEvenP
public import MathlibExt.NumberTheory.Recurrences.LucasPeriodAverageLucasUPeriodLcm
public import MathlibExt.NumberTheory.Recurrences.LucasPeriodAverageMulMemLucasPeriodSetOfPrimeFactors
public import MathlibExt.NumberTheory.Recurrences.LucasPeriodAverageLucasPeriodSetEqLucasIndexDivisibleSet
public import MathlibExt.NumberTheory.Recurrences.LucasPeriodAverageIsLeastLucasPeriodSetEqLucasPeriodOrbitLcm
public import MathlibExt.NumberTheory.Recurrences.LucasPeriodAverageLucasUPeriodOfQEqNegOne
public import MathlibExt.NumberTheory.Recurrences.LucasPeriodAverageIsLeastLucasAverageSetOfOdd
import MathlibExt.NumberTheory.Recurrences.LucasSequenceNegation

/-!
# Periods and integral averages for multiples of six

The theorem `isLeast_lucasAverageSet_of_six_dvd` gives period and average set membership
for a positive multiple of six when both Lucas parameters are congruent to one
modulo every prime divisor of the modulus.
-/

namespace MetaMathlibExt

section Helpers

private theorem nondegenerate_neg_p {P Q : ℤ} (h : IsNondegenerateLucasPair P Q) :
    IsNondegenerateLucasPair (-P) Q := by
  refine ⟨h.1, fun α β hsum hprod hfin => h.2 (-α) (-β) ?_ ?_ ?_⟩
  · rw [← neg_add, hsum, Int.cast_neg, neg_neg]
  · simpa using hprod
  · simpa using hfin

private theorem coprime_sum_factor (params : LucasSequenceParams) (n : ℕ) (h2 : 2 ∣ n)
    (hcong : ∀ ℓ : ℕ, ℓ.Prime → ℓ ∣ n → params.p ≡ 1 [ZMOD ℓ] ∧ -params.q ≡ -1 [ZMOD ℓ]) :
    IsCoprime (n : ℤ) (params.p - params.q - 1) ∧ params.p - params.q - 1 ≠ 0 := by
  have hfactor (ℓ : ℕ) (hℓ : ℓ.Prime) (hd : ℓ ∣ n) :
      ((params.p - params.q - 1 : ℤ) : ZMod ℓ) = -1 := by
    obtain ⟨hP, hQ⟩ := hcong ℓ hℓ hd
    have hp : (params.p : ZMod ℓ) = 1 := by
      simpa using (ZMod.intCast_eq_intCast_iff _ _ ℓ).mpr hP
    have hq : (params.q : ZMod ℓ) = 1 := by
      simpa using (ZMod.intCast_eq_intCast_iff _ _ ℓ).mpr hQ
    simp [hp, hq]
  constructor
  · rw [Int.isCoprime_iff_gcd_eq_one]
    change n.Coprime (params.p - params.q - 1).natAbs
    apply Nat.coprime_of_dvd
    intro ℓ hℓ hℓn hdiv
    let : Fact ℓ.Prime := ⟨hℓ⟩
    have hzero := (ZMod.intCast_zmod_eq_zero_iff_dvd _ ℓ).mpr (Int.natCast_dvd.mpr hdiv)
    rw [hfactor ℓ hℓ hℓn] at hzero
    exact (neg_ne_zero.mpr one_ne_zero) hzero
  · intro hzero
    have h := hfactor 2 Nat.prime_two h2
    rw [hzero, Int.cast_zero] at h
    exact (neg_ne_zero.mpr one_ne_zero) h.symm

end Helpers

@[expose] public section

/-- **Multiples of $6$ in the average set when $P \equiv 1$ and $Q \equiv 1$.** Let $(P, Q)$ be a
nondegenerate Lucas pair with Lucas sequence $U$, period set $S(U)$ and average set $S'(U)$. Let
$n \ge 1$ be divisible by $6$, and suppose that $P \equiv 1$ and $Q \equiv 1 \pmod{\ell}$ for
every prime $\ell$ dividing $n$. Then $n$ is the least element of $S'(U)$ divisible by $n$ and the
least element of $S(U)$ divisible by $n$, and $n$ divides $w_1 + \dots + w_n$ for every integer
sequence $w$ with $w_{j+2} = P w_{j+1} - Q w_j$ for all $j$.

In the paper's notation $a = P$ and $b = -Q$, and the hypotheses read $a \equiv 1$ and
$b \equiv -1 \pmod{\operatorname{rad}(n)}$.

Source: Michal Křížek and Lawrence Somer, *Period Lengths Modulo n and Average of Terms of
Second Order Linear Recurrences*, INTEGERS 24 (2024), Article A36, Theorem 2.21
(`integers-2024-A36-thm-2-21`). -/
public theorem isLeast_lucasAverageSet_of_six_dvd (params : LucasSequenceParams)
    (hnd : IsNondegenerateLucasPair params.p params.q) (n : ℕ) (hn : 0 < n) (h6 : 6 ∣ n)
    (hcong : ∀ ℓ : ℕ, ℓ.Prime → ℓ ∣ n → params.p ≡ 1 [ZMOD ℓ] ∧ -params.q ≡ -1 [ZMOD ℓ]) :
    IsLeast {x | n ∣ x ∧ x ∈ lucasAverageSet params} n ∧
    IsLeast {x | n ∣ x ∧ x ∈ lucasPeriodSet params} n ∧ lucasAllAveragesIntegral params n
    := by
  have h2 : 2 ∣ n := (show 2 ∣ 6 by decide).trans h6
  have h3 : 3 ∣ n := (show 3 ∣ 6 by decide).trans h6
  let negParams : LucasSequenceParams := ⟨-params.p, params.q, params.q_ne_zero⟩
  have hneg := isLeast_lucasAverageSet_of_three_dvd negParams (nondegenerate_neg_p hnd)
    n hn h3 (fun ℓ hℓ hd => ⟨(hcong ℓ hℓ hd).1.neg, (hcong ℓ hℓ hd).2⟩)
  have hnegPer : n ∈ lucasPeriodSet negParams := hneg.2.1.1.2
  obtain ⟨_, hcop, hperiodNeg⟩ := hnegPer
  -- At an even return index only the term congruent to zero changes sign.
  have hperiod : lucasUPeriod params n ∣ n := by
    obtain ⟨h₀, h₁⟩ := (lucasUPeriod_dvd_iff negParams n n).mp hperiodNeg
    have heven : Even n := even_iff_two_dvd.mpr h2
    have hsign : (-1 : ℤ) ^ n = 1 := heven.neg_one_pow
    change (n : ℤ) ∣ lucasU ⟨-params.p, params.q, params.q_ne_zero⟩ n at h₀
    change (n : ℤ) ∣ lucasU ⟨-params.p, params.q, params.q_ne_zero⟩ (n + 1) - 1 at h₁
    rw [(lucasU_lucasV_neg_p params n).1, pow_succ, hsign, one_mul, neg_one_mul, dvd_neg] at h₀
    rw [(lucasU_lucasV_neg_p params (n + 1)).1, pow_succ, pow_succ, hsign] at h₁
    exact (lucasUPeriod_dvd_iff params n n).mpr ⟨h₀, by simpa using h₁⟩
  obtain ⟨hfactor, hne⟩ := coprime_sum_factor params n h2 hcong
  have hsum : lucasAllAveragesIntegral params n :=
    (secondOrder_sum_dvd_of_period_dvd params hne n hn (hcop.mul_right hfactor)).2 n hperiod
  have hper : n ∈ lucasPeriodSet params := ⟨hn, hcop, hperiod⟩
  have havg : n ∈ lucasAverageSet params := ⟨hper, hsum _ (lucasU_add_two params)⟩
  exact ⟨⟨⟨dvd_rfl, havg⟩, fun _ hx => Nat.le_of_dvd hx.2.1.1 hx.1⟩,
    ⟨⟨dvd_rfl, hper⟩, fun _ hx => Nat.le_of_dvd hx.2.1 hx.1⟩, hsum⟩

end

end MetaMathlibExt
