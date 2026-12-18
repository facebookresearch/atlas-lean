/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Mathlib.Tactic.NormNum.LegendreSymbol
import Mathlib.Tactic.NormNum.Prime
import MathlibExt.NumberTheory.Recurrences.LucasSequenceDivisibilityIsLucasFrobeniusPseudoprimeOfIsStrongLucasPseudoprime

/-! # Tests for from strong Lucas to Frobenius pseudoprimes when $Q = \pm 1$

The theorem is applied to strong Lucas pseudoprimes for both $Q = 1$ and $Q = -1$, from both
branches of the strong test ($N \mid U_d$ and $N \mid V_{2^r d}$), and for $Q = -1$ in both
cases $(Q/N) = 1$ and $(Q/N) = -1$. The nondegeneracy hypotheses are proved for the pairs
$(P, -1)$ with $P \ne 0$ and $(P, 1)$ with $|P| \ge 3$.
-/

namespace MathlibExtTest.NumberTheory.Recurrences.LucasSequenceDivisibilityIsLucasFrobeniusPseudoprimeOfIsStrongLucasPseudoprime

open MetaMathlibExt

/-- Roots `α, β` with `α β = Q = ±1` and `α / β` of finite order lie on the unit circle, so
`β = Q * conj α`. -/
private theorem eq_conj_of_isOfFinOrder {α β : ℂ} {Q : ℤ} (hQ : Q = 1 ∨ Q = -1)
    (hprod : α * β = Q) (hfin : IsOfFinOrder (α / β)) : β = Q * (starRingEnd ℂ) α := by
  have hQn : ‖(Q : ℂ)‖ = 1 := by rcases hQ with rfl | rfl <;> simp
  have hβ : β ≠ 0 := by
    rintro rfl
    rw [mul_zero] at hprod
    rcases hQ with rfl | rfl <;> norm_num at hprod
  have h1 : ‖α / β‖ = 1 := hfin.norm_eq_one
  rw [norm_div, div_eq_one_iff_eq (norm_ne_zero_iff.mpr hβ)] at h1
  have h2 : ‖α‖ * ‖α‖ = 1 := by rw [← hQn, ← hprod, norm_mul, h1]
  have hα : α * (starRingEnd ℂ) α = 1 := by
    rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, sq, h2, Complex.ofReal_one]
  linear_combination (starRingEnd ℂ α) * hprod - β * hα

/-- The pair `(P, -1)` with `P ≠ 0` is nondegenerate. -/
private theorem isNondegenerateLucasPair_neg_one {P : ℤ} (hP : P ≠ 0) :
    IsNondegenerateLucasPair P (-1) := by
  refine ⟨by norm_num, fun α β hsum hprod hfin => hP ?_⟩
  have hβ := eq_conj_of_isOfFinOrder (Or.inr rfl) hprod hfin
  rw [hβ] at hsum
  have h := congrArg Complex.re hsum
  simp only [Int.reduceNeg, Int.cast_neg, Int.cast_one, neg_mul, one_mul, Complex.add_re,
    Complex.neg_re, Complex.conj_re, add_neg_cancel, Complex.intCast_re] at h
  exact_mod_cast h.symm

/-- The pair `(P, 1)` with `3 ≤ |P|` is nondegenerate. -/
private theorem isNondegenerateLucasPair_one {P : ℤ} (hP : 3 ≤ |P|) :
    IsNondegenerateLucasPair P 1 := by
  refine ⟨by norm_num, fun α β hsum hprod hfin => ?_⟩
  have hβ := eq_conj_of_isOfFinOrder (Or.inl rfl) hprod hfin
  rw [hβ] at hsum hprod
  have h := congrArg Complex.re hsum
  simp only [Int.cast_one, one_mul, Complex.add_re, Complex.conj_re, Complex.intCast_re] at h
  have hn : Complex.normSq α = 1 := by
    have := congrArg Complex.re hprod
    simpa [Complex.mul_conj] using this
  have hre : α.re ^ 2 ≤ 1 := by
    rw [← hn, Complex.normSq_apply]
    nlinarith [sq_nonneg α.im]
  have hP' : (P : ℝ) ^ 2 ≤ 4 := by rw [← h]; nlinarith
  have h9 : (9 : ℝ) ≤ (P : ℝ) ^ 2 := by
    have : (3 : ℝ) ≤ |(P : ℝ)| := by exact_mod_cast hP
    nlinarith [sq_abs (P : ℝ), abs_nonneg (P : ℝ)]
  linarith

/-- `35 = 5 · 7` is a strong Lucas pseudoprime for `(P, Q) = (6, 1)`: here `D = 32`,
`35 - (D/35) = 36 = 2^2 · 9`, and `35 ∣ U_9`. -/
private theorem isStrongLucasPseudoprime_six_one_35 :
    IsStrongLucasPseudoprime ⟨6, 1, by decide⟩ 35 := by
  have hj : jacobiSym ((6 : ℤ) ^ 2 - 4 * 1) 35 = -1 := by norm_num
  refine ⟨by decide, by norm_num, by norm_num, by decide, 2, 9, by decide, ?_, Or.inl (by decide)⟩
  simp only [lucasPseudoprimeIndex, hj]
  decide

/-- `35` is a Frobenius pseudoprime for `(P, Q) = (6, 1)`: the case `Q = 1`, from the branch
`N ∣ U_d` of the strong test. -/
private theorem isLucasFrobeniusPseudoprime_six_one_35 :
    IsLucasFrobeniusPseudoprime ⟨6, 1, by decide⟩ 35 :=
  isLucasFrobeniusPseudoprime_of_isStrongLucasPseudoprime _
    (isNondegenerateLucasPair_one (by norm_num)) (Or.inl rfl) 35 (by decide)
    isStrongLucasPseudoprime_six_one_35

/-- `49 = 7^2` is a strong Lucas pseudoprime for `(P, Q) = (10, 1)`: here `D = 96`,
`49 - (D/49) = 48 = 2^4 · 3`, and `49 ∣ V_6`. -/
private theorem isStrongLucasPseudoprime_ten_one_49 :
    IsStrongLucasPseudoprime ⟨10, 1, by decide⟩ 49 := by
  have hj : jacobiSym ((10 : ℤ) ^ 2 - 4 * 1) 49 = 1 := by norm_num
  refine ⟨by decide, by norm_num, by norm_num, by decide, 4, 3, by decide, ?_,
    Or.inr ⟨1, by norm_num, by decide⟩⟩
  simp only [lucasPseudoprimeIndex, hj]
  decide

/-- `49` is a Frobenius pseudoprime for `(P, Q) = (10, 1)`: the case `Q = 1`, from the branch
`N ∣ V_{2^r d}` of the strong test. -/
private theorem isLucasFrobeniusPseudoprime_ten_one_49 :
    IsLucasFrobeniusPseudoprime ⟨10, 1, by decide⟩ 49 :=
  isLucasFrobeniusPseudoprime_of_isStrongLucasPseudoprime _
    (isNondegenerateLucasPair_one (by norm_num)) (Or.inl rfl) 49 (by decide)
    isStrongLucasPseudoprime_ten_one_49

/-- `169 = 13^2` is a strong Lucas pseudoprime for `(P, Q) = (2, -1)`: here `D = 8`,
`169 - (D/169) = 168 = 2^3 · 21`, and `169 ∣ U_21`. -/
private theorem isStrongLucasPseudoprime_two_neg_one_169 :
    IsStrongLucasPseudoprime ⟨2, -1, by decide⟩ 169 := by
  have hj : jacobiSym ((2 : ℤ) ^ 2 - 4 * -1) 169 = 1 := by norm_num
  refine ⟨by decide, by norm_num, by norm_num, by decide, 3, 21, by decide, ?_,
    Or.inl (by decide)⟩
  simp only [lucasPseudoprimeIndex, hj]
  decide

/-- `169` is a Frobenius pseudoprime for `(P, Q) = (2, -1)`: the case `Q = -1`, from the branch
`N ∣ U_d` of the strong test. -/
private theorem isLucasFrobeniusPseudoprime_two_neg_one_169 :
    IsLucasFrobeniusPseudoprime ⟨2, -1, by decide⟩ 169 :=
  isLucasFrobeniusPseudoprime_of_isStrongLucasPseudoprime _
    (isNondegenerateLucasPair_neg_one (by norm_num)) (Or.inr rfl) 169 (by decide)
    isStrongLucasPseudoprime_two_neg_one_169

/-- `9` is a strong Lucas pseudoprime for `(P, Q) = (4, -1)`: here `D = 20`,
`9 - (D/9) = 8 = 2^3 · 1`, and `9 ∣ V_2 = 18`. -/
private theorem isStrongLucasPseudoprime_four_neg_one_9 :
    IsStrongLucasPseudoprime ⟨4, -1, by decide⟩ 9 := by
  have hj : jacobiSym ((4 : ℤ) ^ 2 - 4 * -1) 9 = 1 := by norm_num
  refine ⟨by decide, by norm_num, by norm_num, by decide, 3, 1, odd_one, ?_,
    Or.inr ⟨1, by norm_num, by decide⟩⟩
  simp only [lucasPseudoprimeIndex, hj]
  decide

/-- `9` is a Frobenius pseudoprime for `(P, Q) = (4, -1)`: the case `Q = -1`, from the branch
`N ∣ V_{2^r d}` with `r < s - 1`, where `(Q/N) = 1`. -/
private theorem isLucasFrobeniusPseudoprime_four_neg_one_9 :
    IsLucasFrobeniusPseudoprime ⟨4, -1, by decide⟩ 9 :=
  isLucasFrobeniusPseudoprime_of_isStrongLucasPseudoprime _
    (isNondegenerateLucasPair_neg_one (by norm_num)) (Or.inr rfl) 9 (by decide)
    isStrongLucasPseudoprime_four_neg_one_9

/-- `119 = 7 · 17` is a strong Lucas pseudoprime for `(P, Q) = (3, -1)`: here `D = 13`,
`119 - (D/119) = 120 = 2^3 · 15`, and `119 ∣ V_60`. -/
private theorem isStrongLucasPseudoprime_three_neg_one_119 :
    IsStrongLucasPseudoprime ⟨3, -1, by decide⟩ 119 := by
  have hj : jacobiSym ((3 : ℤ) ^ 2 - 4 * -1) 119 = -1 := by norm_num
  refine ⟨by decide, by norm_num, by norm_num, by decide, 3, 15, by decide, ?_,
    Or.inr ⟨2, by norm_num, by decide +kernel⟩⟩
  simp only [lucasPseudoprimeIndex, hj]
  decide

/-- `119` is a Frobenius pseudoprime for `(P, Q) = (3, -1)`: the case `Q = -1`, from the branch
`N ∣ V_{2^r d}` with `r = s - 1`, where `(Q/N) = -1`. In particular `V_119 ≡ 3 [ZMOD 119]`. -/
private theorem isLucasFrobeniusPseudoprime_three_neg_one_119 :
    IsLucasFrobeniusPseudoprime ⟨3, -1, by decide⟩ 119 :=
  isLucasFrobeniusPseudoprime_of_isStrongLucasPseudoprime _
    (isNondegenerateLucasPair_neg_one (by norm_num)) (Or.inr rfl) 119 (by decide)
    isStrongLucasPseudoprime_three_neg_one_119

/-- A corollary of the Frobenius conclusion for `119`: the Dickson congruence
`V_119 ≡ P = 3 [ZMOD 119]`. -/
private theorem lucasV_three_neg_one_119 :
    lucasV ⟨3, -1, by decide⟩ 119 ≡ 3 [ZMOD 119] :=
  isLucasFrobeniusPseudoprime_three_neg_one_119.2.2.2.1.2.2.2.2

/-! ### Strong Lucas pseudoprimes are Euler–Lucas pseudoprimes

`isEulerLucasPseudoprime_of_isStrongLucasPseudoprime` is applied to strong Lucas pseudoprimes
from both branches of the strong test (`N ∣ U_d` and `N ∣ V_{2^r d}`), covering both cases of
the Euler–Lucas conclusion: `(Q/N) = 1` (with `Q = 5` and `Q = 1`) and `(Q/N) = -1` (with
`Q = -1`).
-/

namespace EulerLucas

/-- `9` is an Euler–Lucas pseudoprime for `(P, Q) = (1, 5)`: here `(Q/N) = (5/9) = 1`,
from the branch `N ∣ V_{2^r d}` of the strong test with `r < s - 1`. -/
private theorem isEulerLucasPseudoprime_one_five_nine :
    IsEulerLucasPseudoprime ⟨1, 5, by decide⟩ 9 :=
  isEulerLucasPseudoprime_of_isStrongLucasPseudoprime _ _ isStrongLucasPseudoprime_one_five_nine

/-- A corollary for `9`: `9 ∣ U_4`, the `(Q/N) = 1` case of the Euler–Lucas conclusion. -/
private theorem dvd_lucasU_one_five_nine : (9 : ℤ) ∣ lucasU ⟨1, 5, by decide⟩ 4 := by
  have hEL := isEulerLucasPseudoprime_one_five_nine
  have hjQ : jacobiSym (5 : ℤ) 9 = 1 := by norm_num
  have hU := hEL.2.2.2.2.1 hjQ
  have hjD : jacobiSym ((1 : ℤ) ^ 2 - 4 * 5) 9 = 1 := by norm_num
  simp only [lucasPseudoprimeIndex, hjD] at hU
  exact hU

/-- `35 = 5 · 7` is a strong Lucas pseudoprime for `(P, Q) = (6, 1)`: here `D = 32`,
`35 - (D/35) = 36 = 2^2 · 9`, and `35 ∣ U_9`. -/
private theorem isStrongLucasPseudoprime_six_one_35 :
    IsStrongLucasPseudoprime ⟨6, 1, by decide⟩ 35 := by
  have hj : jacobiSym ((6 : ℤ) ^ 2 - 4 * 1) 35 = -1 := by norm_num
  refine ⟨by decide, by norm_num, by norm_num, by decide, 2, 9, by decide, ?_, Or.inl (by decide)⟩
  simp only [lucasPseudoprimeIndex, hj]
  decide

/-- `35` is an Euler–Lucas pseudoprime for `(P, Q) = (6, 1)`: the case `(Q/N) = 1`, from the
branch `N ∣ U_d` of the strong test. -/
private theorem isEulerLucasPseudoprime_six_one_35 :
    IsEulerLucasPseudoprime ⟨6, 1, by decide⟩ 35 :=
  isEulerLucasPseudoprime_of_isStrongLucasPseudoprime _ _ isStrongLucasPseudoprime_six_one_35

/-- A corollary for `35`: `35 ∣ U_18`, the `(Q/N) = 1` case of the Euler–Lucas conclusion. -/
private theorem dvd_lucasU_six_one_35 : (35 : ℤ) ∣ lucasU ⟨6, 1, by decide⟩ 18 := by
  have hEL := isEulerLucasPseudoprime_six_one_35
  have hjQ : jacobiSym (1 : ℤ) 35 = 1 := by norm_num
  have hU := hEL.2.2.2.2.1 hjQ
  have hjD : jacobiSym ((6 : ℤ) ^ 2 - 4 * 1) 35 = -1 := by norm_num
  simp only [lucasPseudoprimeIndex, hjD] at hU
  exact hU

/-- `119 = 7 · 17` is a strong Lucas pseudoprime for `(P, Q) = (3, -1)`: here `D = 13`,
`119 - (D/119) = 120 = 2^3 · 15`, and `119 ∣ V_60`. -/
private theorem isStrongLucasPseudoprime_three_neg_one_119 :
    IsStrongLucasPseudoprime ⟨3, -1, by decide⟩ 119 := by
  have hj : jacobiSym ((3 : ℤ) ^ 2 - 4 * -1) 119 = -1 := by norm_num
  refine ⟨by decide, by norm_num, by norm_num, by decide, 3, 15, by decide, ?_,
    Or.inr ⟨2, by norm_num, by decide +kernel⟩⟩
  simp only [lucasPseudoprimeIndex, hj]
  decide

/-- `119` is an Euler–Lucas pseudoprime for `(P, Q) = (3, -1)`: the case `(Q/N) = -1`, from the
branch `N ∣ V_{2^r d}` of the strong test with `r = s - 1`. -/
private theorem isEulerLucasPseudoprime_three_neg_one_119 :
    IsEulerLucasPseudoprime ⟨3, -1, by decide⟩ 119 :=
  isEulerLucasPseudoprime_of_isStrongLucasPseudoprime _ _ isStrongLucasPseudoprime_three_neg_one_119

/-- A corollary for `119`: `119 ∣ V_60`, the `(Q/N) = -1` case of the Euler–Lucas conclusion. -/
private theorem dvd_lucasV_three_neg_one_119 :
    (119 : ℤ) ∣ lucasV ⟨3, -1, by decide⟩ 60 := by
  have hEL := isEulerLucasPseudoprime_three_neg_one_119
  have hjQ : jacobiSym (-1 : ℤ) 119 = -1 := by norm_num
  have hV := hEL.2.2.2.2.2 hjQ
  have hjD : jacobiSym ((3 : ℤ) ^ 2 - 4 * -1) 119 = -1 := by norm_num
  simp only [lucasPseudoprimeIndex, hjD] at hV
  exact hV

end EulerLucas

end MathlibExtTest.NumberTheory.Recurrences.LucasSequenceDivisibilityIsLucasFrobeniusPseudoprimeOfIsStrongLucasPseudoprime
