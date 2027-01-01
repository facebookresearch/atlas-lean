/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.Recurrences.LucasPeriodAverageLucasPeriodSetOfQEqPmOne
import MathlibExt.NumberTheory.Recurrences.LucasPeriodAverageLucasPeriodOrbitLcmTwoThree
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Complex.Norm
import Mathlib.Analysis.Normed.Ring.Finite
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Tests for the period and average sets of Lucas sequences with `Q = ±1`

For $Q = -1$: with $P = 3$, the least element of $S'(U)$ divisible by $2$ is $L(2) = 6$, and $6$
divides $U_1 + \cdots + U_6 = 516$. With $P = 6$, the least element of $S(U)$ divisible by $3$ is
$L(3) = 6 \equiv 2 \pmod 4$, so the least element of $S'(U)$ divisible by $3$ is $12$. With $P = 4$,
no element of $S'(U)$ is even, and $2 \nmid U_1 + U_2 = 5$.

For $Q = 1$: with $P = 5$, the number $9$ is the least element of $S(U)$ and of $S'(U)$ divisible
by $9$, since $3 \mid P - 2$, and $9$ divides $U_1 + \cdots + U_9 = 366966$. With $P = 4$, the least
element of $S(U)$ divisible by $2$ is $2 \equiv 2 \pmod 4$, so the least element of $S'(U)$
divisible by $2$ is $4$. With $P = 10$, no element of $S'(U)$ is divisible by $3$, since
$\gcd(3, P + 2) = 3$.

## References

* Michal Křížek and Lawrence Somer, *Period Lengths Modulo n and Average of Terms of
  Second Order Linear Recurrences*, INTEGERS 24 (2024), Article A36, Theorems 2.24 and 2.25.
-/

namespace MathlibExtTest.NumberTheory.Recurrences.LucasPeriodAverageLucasPeriodSetOfQEqPmOne

open MetaMathlibExt

-- The same argument as the private `neg_one_nondegenerate` of the tests of
-- `LucasPeriodAverageLucasUPeriodOfQEqNegOne`.
private theorem neg_one_nondegenerate (P : ℤ) (hP : P ≠ 0) :
    IsNondegenerateLucasPair P (-1) := by
  refine ⟨by norm_num, ?_⟩
  intro α β hsum hprod hfin
  have hβ : β ≠ 0 := by
    intro h
    simp only [h, mul_zero] at hprod
    norm_num at hprod
  have hn : ‖α‖ = ‖β‖ := by
    have h := hfin.norm_eq_one
    rw [norm_div] at h
    exact (div_eq_one_iff_eq (norm_ne_zero_iff.mpr hβ)).mp h
  have hsq := congrArg (fun r : ℝ => r ^ 2) hn
  simp only [Complex.sq_norm, Complex.normSq_apply] at hsq
  have hr := congrArg Complex.re hsum
  have hi := congrArg Complex.im hsum
  have hp := congrArg Complex.re hprod
  norm_num only [Complex.add_re, Complex.add_im, Complex.mul_re, Complex.one_re,
    Complex.one_im, Complex.neg_re, Complex.intCast_re, Complex.intCast_im] at hr hi hp
  have hbi : β.im = -α.im := by linarith
  rw [hbi] at hsq hp
  have hmul : (α.re - β.re) * (P : ℝ) = 0 := by
    rw [← hr]
    nlinarith [hsq]
  have hPReal : (P : ℝ) ≠ 0 := by exact_mod_cast hP
  have hab : α.re = β.re := sub_eq_zero.mp ((mul_eq_zero.mp hmul).resolve_right hPReal)
  rw [hab] at hp
  nlinarith [sq_nonneg β.re, sq_nonneg α.im]

-- For `Q = 1` and `P ≥ 3`: if `α / β` had finite order, then `‖α‖ = ‖β‖ = 1`, since `α β = 1`,
-- and `P = α + β` would have norm at most `2`.
private theorem one_nondegenerate (P : ℤ) (hP : 3 ≤ P) : IsNondegenerateLucasPair P 1 := by
  refine ⟨one_ne_zero, ?_⟩
  intro α β hsum hprod hfin
  have hβ : β ≠ 0 := by
    intro h
    simp [h] at hprod
  have hn : ‖α‖ = ‖β‖ := by
    have h := hfin.norm_eq_one
    rw [norm_div] at h
    exact (div_eq_one_iff_eq (norm_ne_zero_iff.mpr hβ)).mp h
  have hprodn : ‖α‖ * ‖α‖ = 1 := by
    have h := congrArg norm hprod
    rw [norm_mul, ← hn] at h
    simpa using h
  have hα1 : ‖α‖ = 1 :=
    (mul_self_eq_one_iff.mp hprodn).resolve_right (by linarith [norm_nonneg α])
  have hle : ‖(P : ℂ)‖ ≤ 2 := by
    rw [← hsum]
    calc ‖α + β‖ ≤ ‖α‖ + ‖β‖ := norm_add_le _ _
      _ = 2 := by rw [← hn, hα1]; norm_num
  rw [Complex.norm_intCast] at hle
  have hPr : (3 : ℝ) ≤ P := by exact_mod_cast hP
  have := le_abs_self (P : ℝ)
  linarith

private def threeNeg : LucasSequenceParams := ⟨3, -1, by decide⟩
private def sixNeg : LucasSequenceParams := ⟨6, -1, by decide⟩
private def fourNeg : LucasSequenceParams := ⟨4, -1, by decide⟩
private def fiveOne : LucasSequenceParams := ⟨5, 1, by decide⟩
private def fourOne : LucasSequenceParams := ⟨4, 1, by decide⟩
private def tenOne : LucasSequenceParams := ⟨10, 1, by decide⟩

/-! ### `Q = -1` -/

private theorem threeNeg_nd : IsNondegenerateLucasPair threeNeg.p threeNeg.q :=
  neg_one_nondegenerate 3 (by norm_num)

-- `P = 3 ≡ 3 (mod 6)`, so `L(2) = 6`, and `6` is the least element of `S'(U)` divisible by `2`.
example : lucasPeriodOrbitLcm threeNeg 2 = 6 :=
  ((lucasPeriodSet_of_q_eq_neg_one threeNeg rfl threeNeg_nd).2.2.2.2.1 (by decide)).2.2 (by decide)

example : IsLeast {x | 2 ∣ x ∧ x ∈ lucasAverageSet threeNeg} 6 := by
  have h := (lucasPeriodSet_of_q_eq_neg_one threeNeg rfl threeNeg_nd).2.2.2.2.1 (by decide)
  rw [← h.2.2 (by decide)]
  exact (h.1 2 two_pos).1

-- `U_1 + ⋯ + U_6 = 1 + 3 + 10 + 33 + 109 + 360 = 516 = 6 * 86`.
example : ∑ k ∈ Finset.Icc 1 6, lucasU threeNeg k = 516 := by decide

private theorem sixNeg_nd : IsNondegenerateLucasPair sixNeg.p sixNeg.q :=
  neg_one_nondegenerate 6 (by norm_num)

-- `P = 6`: Theorem 2.9 gives `L(3) = 6 ≡ 2 (mod 4)`, so the least element of `S'(U)` divisible by
-- `3` is `12`, not `6`.
private theorem sixNeg_L3 : lucasPeriodOrbitLcm sixNeg 3 = 6 :=
  ((lucasPeriodOrbitLcm_two_three sixNeg).2.2.2.2.2.2.2.2.2.1 (by decide) (by decide)).2

example : IsLeast {x | 3 ∣ x ∧ x ∈ lucasPeriodSet sixNeg} 6 :=
  sixNeg_L3 ▸ ((lucasPeriodSet_of_q_eq_neg_one sixNeg rfl sixNeg_nd).1 3 (by norm_num)).2

example : IsLeast {x | 3 ∣ x ∧ x ∈ lucasAverageSet sixNeg} 12 := by
  have h := (((lucasPeriodSet_of_q_eq_neg_one sixNeg rfl sixNeg_nd).2.2.2.2.2.1 (by decide)).1 3
    (by norm_num)).2 (by rw [sixNeg_L3])
  rw [sixNeg_L3] at h
  exact h.1

private theorem fourNeg_nd : IsNondegenerateLucasPair fourNeg.p fourNeg.q :=
  neg_one_nondegenerate 4 (by norm_num)

-- `P = 4 ≡ 0 (mod 4)`: no element of `S'(U)` is even, and `U_1 + U_2 = 5`.
example : ¬ ∃ x, 2 ∣ x ∧ x ∈ lucasAverageSet fourNeg :=
  (((lucasPeriodSet_of_q_eq_neg_one fourNeg rfl fourNeg_nd).2.2.2.2.2.2 (by decide)).1 2 le_rfl).2

example : ¬ (2 : ℤ) ∣ ∑ k ∈ Finset.Icc 1 2, lucasU fourNeg k :=
  ((lucasPeriodSet_of_q_eq_neg_one fourNeg rfl fourNeg_nd).2.2.2.2.2.2 (by decide)).2.1 2 two_pos
    even_two

example : ∑ k ∈ Finset.Icc 1 2, lucasU fourNeg k = 5 := by decide

/-! ### `Q = 1` -/

private theorem fiveOne_nd : IsNondegenerateLucasPair fiveOne.p fiveOne.q :=
  one_nondegenerate 5 (by norm_num)

example : ∃ x, 7 ∣ x ∧ x ∈ lucasPeriodSet fiveOne :=
  (lucasPeriodSet_of_q_eq_one fiveOne rfl fiveOne_nd).1 7 (by norm_num)

-- `P = 5`: every prime factor of `9` divides `P - 2 = 3`.
example : IsLeast {x | 9 ∣ x ∧ x ∈ lucasPeriodSet fiveOne} 9 ∧
    IsLeast {x | 9 ∣ x ∧ x ∈ lucasAverageSet fiveOne} 9 ∧ lucasAllAveragesIntegral fiveOne 9 := by
  refine (lucasPeriodSet_of_q_eq_one fiveOne rfl fiveOne_nd).2.2.1 9 (by decide) fun ℓ hℓ hd => ?_
  obtain rfl := (Nat.prime_dvd_prime_iff_eq hℓ Nat.prime_three).mp
    (hℓ.dvd_of_dvd_pow (show ℓ ∣ 3 ^ 2 from hd))
  decide

-- `U_1 + ⋯ + U_9 = 366966 = 9 * 40774`.
example : ∑ k ∈ Finset.Icc 1 9, lucasU fiveOne k = 366966 := by decide

private theorem fourOne_nd : IsNondegenerateLucasPair fourOne.p fourOne.q :=
  one_nondegenerate 4 (by norm_num)

-- `P = 4`: `U_2 = 4` and `U_3 = 15`, so the period modulo `2` divides `2`, and `2` is the least
-- element of `S(U)` divisible by `2`.
private theorem fourOne_two : IsLeast {x | 2 ∣ x ∧ x ∈ lucasPeriodSet fourOne} 2 := by
  refine ⟨⟨dvd_rfl, two_pos, ?_, ?_⟩, fun x hx => Nat.le_of_dvd hx.2.1 hx.1⟩
  · exact isCoprime_one_right
  · exact (lucasUPeriod_dvd_iff fourOne 2 2).mpr ⟨by decide, by decide⟩

-- As `2 ≡ 2 (mod 4)`, the least element of `S'(U)` divisible by `2` is `4`.
example : IsLeast {x | 2 ∣ x ∧ x ∈ lucasAverageSet fourOne} 4 ∧
    lucasAllAveragesIntegral fourOne 4 :=
  (((lucasPeriodSet_of_q_eq_one fourOne rfl fourOne_nd).2.2.2.2.2.1 (by decide)) 2 2 two_pos
    fourOne_two).1 (by norm_num)

-- The prime `2` divides both `2` and `6 (P ^ 2 - 4) = 72`.
example : 1 < 2 ∧ ∃ ℓ : ℕ, ℓ.Prime ∧ (ℓ : ℤ) ∣ 6 * (fourOne.p ^ 2 - 4) ∧ ℓ ∣ 2 :=
  (lucasPeriodSet_of_q_eq_one fourOne rfl fourOne_nd).2.1 2 2 one_lt_two fourOne_two

private theorem tenOne_nd : IsNondegenerateLucasPair tenOne.p tenOne.q :=
  one_nondegenerate 10 (by norm_num)

-- `P = 10 ≡ 2 (mod 4)` and `gcd(3, P + 2) = 3`.
example : ¬ ∃ x, 3 ∣ x ∧ x ∈ lucasAverageSet tenOne :=
  (lucasPeriodSet_of_q_eq_one tenOne rfl tenOne_nd).2.2.2.2.2.2.2 (by decide) 3 (by norm_num)
    (Or.inr (by decide))

end MathlibExtTest.NumberTheory.Recurrences.LucasPeriodAverageLucasPeriodSetOfQEqPmOne
