/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.ShiftedZetaMoments.Energy

/-! # A constant term and a pair of phases -/

namespace MathlibExtTest.NumberTheory.ShiftedZetaMoments

open MathlibExt.NumberTheory.ShiftedZetaMoments
open scoped BigOperators ComplexConjugate

example (P : Finset ℕ) :
    0 ≤ 𝔼 w : P → Fin 4, (rootPhase 3 w * conj (rootPhase 5 w)).re := by
  simpa using (Majorizes.term P (n := 3) (by decide) 1).correlation
    (Majorizes.term P (n := 5) (by decide) 1)

example (T : ℝ) (h : 1 ≤ T) : (∫ _t in T..2 * T, (1 : ℝ)) ≤ 5 * T := by
  simpa using (Majorizes.const ∅ (zero_le_one' ℝ)).integral_le (zero_lt_one.trans_le h)
    (by simpa using Real.log_nonneg h)

end MathlibExtTest.NumberTheory.ShiftedZetaMoments
