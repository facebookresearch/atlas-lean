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

/-!
# Closure of the Lucas period set

This module proves `MetaMathlibExt.lcm_mem_lucasPeriodSet`.
-/

namespace MetaMathlibExt

@[expose] public section

section Helpers

variable {params : LucasSequenceParams} {x y : ℕ}

private theorem averages_of_mem_of_dvd (hx : x ∈ lucasPeriodSet params) (hxy : x ∣ y)
    (hcop : (params.p - params.q - 1 ≠ 0 ∧ IsCoprime (params.p - params.q - 1) (y : ℤ)) ∨
      (params.p - params.q - 1 = 0 ∧ IsCoprime (params.q - 1) (y : ℤ))) :
    x ∈ lucasAverageSet params ∧ lucasAllAveragesIntegral params x := by
  have hd := Int.natCast_dvd_natCast.mpr hxy
  have h := (mul_mem_lucasPeriodSet_of_primeFactors params 1 x Nat.one_pos hx
    (fun ℓ hℓ h => (hℓ.not_dvd_one h).elim)).2
  rw [one_mul] at h
  apply h
  rcases hcop with ⟨hne, hcop⟩ | ⟨heq, hcop⟩
  · exact Or.inl ⟨hne, hcop.of_isCoprime_of_dvd_right hd⟩
  · exact Or.inr ⟨heq, hcop.of_isCoprime_of_dvd_right hd⟩

end Helpers

/-- **Closure of the period set under lcm and products.** Let $U$ be the Lucas sequence with
parameters $P$ and $Q \ne 0$, given by $U_0 = 0$, $U_1 = 1$ and $U_{k+2} = P U_{k+1} - Q U_k$. Let
$S(U)$ be the set of positive integers $n$ coprime to $Q$ such that the period $\pi_U(n)$ of $U$
modulo $n$ divides $n$, and let $S'(U)$ be the set of $n \in S(U)$ with
$n \mid U_1 + \dots + U_n$. Say that a natural number $x$ has integral averages if
$x \mid w_1 + \dots + w_x$ for every integer sequence $(w_k)_{k \ge 0}$ with
$w_{k+2} = P w_{k+1} - Q w_k$ for all $k$, and that $x$ satisfies the coprimality condition if
either $P - Q - 1 \ne 0$ and $\gcd(P - Q - 1, x) = 1$, or $P - Q - 1 = 0$ and
$\gcd(Q - 1, x) = 1$. Then for all $m, n \in S(U)$, both $\operatorname{lcm}(m, n)$ and $mn$ lie
in $S(U)$, and if $mn$ satisfies the coprimality condition, then each of $m$, $n$,
$\operatorname{lcm}(m, n)$ and $mn$ lies in $S'(U)$ and has integral averages. Moreover, for every
positive integer $r$ and every $c$, if $c$ is the least element of $S(U)$ divisible by $r$ and $c$
satisfies the coprimality condition, then $c$ is also the least element of $S'(U)$ divisible by
$r$, and $c$ has integral averages.

In the paper's notation $a = P$ and $b = -Q$, so $P - Q - 1 = a + b - 1$ and $Q - 1 = -b - 1$.

Source: Michal Křížek and Lawrence Somer, *Period Lengths Modulo n and Average of Terms of
Second Order Linear Recurrences*, INTEGERS 24 (2024), Article A36, Theorem 2.4
(`integers-2024-A36-thm-2-4`). -/
public theorem lcm_mem_lucasPeriodSet (params : LucasSequenceParams) :
    (∀ m n, m ∈ lucasPeriodSet params → n ∈ lucasPeriodSet params →
      Nat.lcm m n ∈ lucasPeriodSet params ∧ m * n ∈ lucasPeriodSet params ∧
      ((params.p - params.q - 1 ≠ 0 ∧ IsCoprime (params.p - params.q - 1) ((m * n : ℕ) : ℤ)) ∨
          (params.p - params.q - 1 = 0 ∧ IsCoprime (params.q - 1) ((m * n : ℕ) : ℤ)) →
        ∀ x ∈ ({m, n, Nat.lcm m n, m * n} : Finset ℕ),
          x ∈ lucasAverageSet params ∧ lucasAllAveragesIntegral params x)) ∧
    (∀ r c : ℕ, 0 < r → IsLeast {x | r ∣ x ∧ x ∈ lucasPeriodSet params} c →
      ((params.p - params.q - 1 ≠ 0 ∧ IsCoprime (params.p - params.q - 1) (c : ℤ)) ∨
          (params.p - params.q - 1 = 0 ∧ IsCoprime (params.q - 1) (c : ℤ))) →
      IsLeast {x | r ∣ x ∧ x ∈ lucasAverageSet params} c ∧ lucasAllAveragesIntegral params c)
    := by
  classical
  constructor
  · intro m n hm hn
    have hcop : IsCoprime ((m * n : ℕ) : ℤ) params.q := by
      rw [Nat.cast_mul]
      exact hm.2.1.mul_left hn.2.1
    have hl : Nat.lcm m n ∈ lucasPeriodSet params := by
      refine ⟨Nat.lcm_pos hm.1 hn.1, hcop.of_isCoprime_of_dvd_left
        (Int.natCast_dvd_natCast.mpr (Nat.lcm_dvd_mul m n)), ?_⟩
      rw [(lucasUPeriod_lcm params m n hm.1 hn.1 hcop).1]
      exact Nat.lcm_dvd (hm.2.2.trans (Nat.dvd_lcm_left m n))
        (hn.2.2.trans (Nat.dvd_lcm_right m n))
    -- The gcd introduces no prime factors beyond those already in the lcm.
    have hp : m * n ∈ lucasPeriodSet params := by
      rw [← Nat.gcd_mul_lcm m n]
      exact (mul_mem_lucasPeriodSet_of_primeFactors params (Nat.gcd m n) (Nat.lcm m n)
        (Nat.gcd_pos_of_pos_left n hm.1) hl
        (fun ℓ _ h => h.trans ((Nat.gcd_dvd_left m n).trans (Nat.dvd_lcm_left m n)))).1
    refine ⟨hl, hp, fun h x hx => ?_⟩
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with hx | hx | hx | hx <;> subst x
    · exact averages_of_mem_of_dvd hm (dvd_mul_right m n) h
    · exact averages_of_mem_of_dvd hn (dvd_mul_left n m) h
    · exact averages_of_mem_of_dvd hl (Nat.lcm_dvd_mul m n) h
    · exact averages_of_mem_of_dvd hp dvd_rfl h
  · intro r c _ hc hcop
    obtain ⟨havg, hall⟩ := averages_of_mem_of_dvd hc.1.2 dvd_rfl hcop
    exact ⟨⟨⟨hc.1.1, havg⟩, fun _ hx => hc.2 ⟨hx.1, hx.2.1⟩⟩, hall⟩

end

end MetaMathlibExt
