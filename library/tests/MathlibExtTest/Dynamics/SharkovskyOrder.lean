/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Dynamics.SharkovskyOrder

import Mathlib.Tactic.Simproc.Factors

/-!
# Tests for the Sharkovsky order

These examples exercise the branches of
`WantedExt.Dynamics.SharkovskyOrder.sharkovskyGT` and use
`WantedExt.Dynamics.SharkovskyOrder.sharkovskyGT_isStrictLinearOrder` for
irreflexivity, transitivity across blocks, and the equality and reverse
alternatives of trichotomy.

The private test helper `MathlibExtTest.Dynamics.SharkovskyOrder.eq_of_incomparable`
exercises the equality alternative when neither integer precedes the other.

The private comparison tests
`MathlibExtTest.Dynamics.SharkovskyOrder.six_precedes_ten`,
`MathlibExtTest.Dynamics.SharkovskyOrder.ten_precedes_twelve`,
`MathlibExtTest.Dynamics.SharkovskyOrder.twelve_precedes_eight`, and
`MathlibExtTest.Dynamics.SharkovskyOrder.sixteen_precedes_eight` cover equal
exponents, increasing exponents, crossing to pure powers, and descending pure
powers, respectively.
-/

public section

namespace MathlibExtTest.Dynamics.SharkovskyOrder

open WantedExt.Dynamics.SharkovskyOrder

private theorem six_precedes_ten : sharkovskyGT (6 : ℕ+) 10 := by
  change sharkovskyGT (⟨6, by decide⟩ : ℕ+) ⟨10, by decide⟩
  simp only [sharkovskyGT, twoExp, PNat.mk_coe,
    ← Nat.primeFactorsList_count_eq, Nat.primeFactorsList_ofNat]
  decide

private theorem ten_precedes_twelve : sharkovskyGT (10 : ℕ+) 12 := by
  change sharkovskyGT (⟨10, by decide⟩ : ℕ+) ⟨12, by decide⟩
  simp only [sharkovskyGT, twoExp, PNat.mk_coe,
    ← Nat.primeFactorsList_count_eq, Nat.primeFactorsList_ofNat]
  decide

private theorem twelve_precedes_eight : sharkovskyGT (12 : ℕ+) 8 := by
  change sharkovskyGT (⟨12, by decide⟩ : ℕ+) ⟨8, by decide⟩
  simp only [sharkovskyGT, twoExp, PNat.mk_coe,
    ← Nat.primeFactorsList_count_eq, Nat.primeFactorsList_ofNat]
  decide

private theorem sixteen_precedes_eight : sharkovskyGT (16 : ℕ+) 8 := by
  change sharkovskyGT (⟨16, by decide⟩ : ℕ+) ⟨8, by decide⟩
  simp only [sharkovskyGT, twoExp, PNat.mk_coe,
    ← Nat.primeFactorsList_count_eq, Nat.primeFactorsList_ofNat]
  decide

example : ¬sharkovskyGT (12 : ℕ+) 12 :=
  sharkovskyGT_isStrictLinearOrder.1 12

example : sharkovskyGT (10 : ℕ+) 8 :=
  sharkovskyGT_isStrictLinearOrder.2.1 10 12 8 ten_precedes_twelve twelve_precedes_eight

example : sharkovskyGT (16 : ℕ+) 4 :=
  sharkovskyGT_isStrictLinearOrder.2.1 16 8 4 sixteen_precedes_eight (by
    change sharkovskyGT (⟨8, by decide⟩ : ℕ+) ⟨4, by decide⟩
    simp only [sharkovskyGT, twoExp, PNat.mk_coe,
      ← Nat.primeFactorsList_count_eq, Nat.primeFactorsList_ofNat]
    decide)

/-- `MathlibExtTest.Dynamics.SharkovskyOrder.eq_of_incomparable` derives equality
when neither positive integer precedes the other in the Sharkovsky order. -/
private theorem eq_of_incomparable (m n : ℕ+) (hmn : ¬sharkovskyGT m n) (hnm : ¬sharkovskyGT n m) :
    m = n := by
  rcases sharkovskyGT_isStrictLinearOrder.2.2 m n with h | h | h
  · exact False.elim (hmn h)
  · exact h
  · exact False.elim (hnm h)

example : sharkovskyGT (6 : ℕ+) 10 := by
  rcases sharkovskyGT_isStrictLinearOrder.2.2 10 6 with h | h | h
  · have hself := sharkovskyGT_isStrictLinearOrder.2.1 6 10 6 six_precedes_ten h
    exact False.elim (sharkovskyGT_isStrictLinearOrder.1 6 hself)
  · exact False.elim ((by decide : (10 : ℕ+) ≠ 6) h)
  · exact h

end MathlibExtTest.Dynamics.SharkovskyOrder
