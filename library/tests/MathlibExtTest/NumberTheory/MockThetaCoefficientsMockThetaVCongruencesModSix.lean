/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.MockThetaCoefficientsMockThetaVCongruencesModSix

/-!
# Instances of the congruences for the mock theta function at the prime five
-/

open MetaMathlibExt PowerSeries

local instance : Fact (Nat.Prime 5) := ⟨by decide⟩

private lemma legendre_five : legendreSym 5 (-18) = -1 := by
  rw [legendreSym.eq_neg_one_iff]
  rintro ⟨x, hx⟩
  exact (by decide : ∀ y : ZMod 5, ((-18 : ℤ) : ZMod 5) ≠ y * y) x hx

example : coeff 419 mockThetaV ≡
    coeff 2 (3 * qEulerProduct 1 * qEulerProduct 6 ^ 3) [ZMOD 6] := by
  exact (mockThetaV_congruences_mod_six 5 1 (by decide) legendre_five).1 2

example : coeff 8969 mockThetaV ≡ 0 [ZMOD 6] := by
  exact (mockThetaV_congruences_mod_six 5 1 (by decide) legendre_five).2 3 1
    (by decide) (by decide)
