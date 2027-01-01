/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.Recurrences.LucasPeriodAverageLucasUPeriodEqLcmOrderOf

/-!
# Tests for Wyler's theorem on the period of a Lucas sequence

The general form `MetaMathlibExt.lucasUPeriod_eq_lcm_orderOf_of_pos` applies to the degenerate
pair $(P, Q) = (0, 1)$, whose sequence $0, 1, 0, -1, 0, 1, \dots$ has period $4$ modulo $3$,
restricted period $2$, and $Q$ of order $1$; the page's statement excludes this pair.
-/

namespace MathlibExtTest.NumberTheory.Recurrences.LucasPeriodAverageLucasUPeriodEqLcmOrderOf

open MetaMathlibExt

/-- The degenerate Lucas parameters $(P, Q) = (0, 1)$. -/
private def wylerDegenerateParams : LucasSequenceParams := ⟨0, 1, one_ne_zero⟩

private theorem wylerDegenerate_lucasU_two : lucasU wylerDegenerateParams 2 = 0 := by
  simp [lucasU, wylerDegenerateParams]

private theorem wylerDegenerate_lucasU_three : lucasU wylerDegenerateParams 3 = -1 := by
  simp [lucasU, wylerDegenerateParams]

/-- The restricted period of $U(0, 1)$ modulo $3$ is $2$. -/
private theorem wylerDegenerate_restricted :
    lucasURestrictedPeriod wylerDegenerateParams 3 = 2 := by
  have hmem : 2 ∈ {s : ℕ | 0 < s ∧ ((3 : ℕ) : ℤ) ∣ lucasU wylerDegenerateParams s ∧
      IsCoprime (lucasU wylerDegenerateParams (s + 1)) ((3 : ℕ) : ℤ)} := by
    refine ⟨by norm_num, by rw [wylerDegenerate_lucasU_two]; exact dvd_zero _, ?_⟩
    rw [wylerDegenerate_lucasU_three]
    exact isCoprime_one_left.neg_left
  have hle : lucasURestrictedPeriod wylerDegenerateParams 3 ≤ 2 := Nat.sInf_le hmem
  obtain ⟨hpos, hdvd, -⟩ := Nat.sInf_mem ⟨2, hmem⟩
  have hne : lucasURestrictedPeriod wylerDegenerateParams 3 ≠ 1 := by
    intro h1
    change ((3 : ℕ) : ℤ) ∣ lucasU wylerDegenerateParams
      (lucasURestrictedPeriod wylerDegenerateParams 3) at hdvd
    rw [h1, lucasU_one] at hdvd
    norm_num at hdvd
  change 0 < lucasURestrictedPeriod wylerDegenerateParams 3 at hpos
  omega

/-- The general form gives the period $4 = 2 \operatorname{lcm}(1, 2)$ of $U(0, 1)$ modulo $3$:
the $2$-adic valuations of the order $1$ and the restricted period $2$ differ. -/
example : lucasUPeriod wylerDegenerateParams 3 = 4 := by
  have hcop : IsCoprime ((3 : ℕ) : ℤ) wylerDegenerateParams.q := by
    change IsCoprime ((3 : ℕ) : ℤ) 1
    exact isCoprime_one_right
  have hord : orderOf (wylerDegenerateParams.q : ZMod 3) = 1 := by
    simp [wylerDegenerateParams]
  have h := ((lucasUPeriod_eq_lcm_orderOf_of_pos wylerDegenerateParams 3 (by norm_num) hcop).2
    3 1 Nat.prime_three (by norm_num) le_rfl (by norm_num)).1
  rw [hord, wylerDegenerate_restricted] at h
  exact h (by simp [Nat.padicValNat_def])

end MathlibExtTest.NumberTheory.Recurrences.LucasPeriodAverageLucasUPeriodEqLcmOrderOf
