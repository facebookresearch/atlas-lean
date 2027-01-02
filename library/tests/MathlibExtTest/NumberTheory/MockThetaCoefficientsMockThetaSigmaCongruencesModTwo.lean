/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.MockThetaCoefficientsMockThetaSigmaCongruencesModTwo

namespace MathlibExtTest.NumberTheory.MockThetaCoefficientsMockThetaSigmaCongruencesModTwo

open PowerSeries MetaMathlibExt

private instance instPrimeFive : Fact (Nat.Prime 5) := ⟨by decide⟩

private theorem five_nonsquare : legendreSym 5 (-2) = -1 := by
  apply (legendreSym.eq_neg_one_iff 5).2
  change ¬ ∃ x : ZMod 5, (3 : ZMod 5) = x * x
  decide

-- At p = 5 and α = 1 the progression starts at 23 and has stride 50.
example (i : ℕ) : coeff i (qEulerProduct 3 * PowerSeries.mk (fun n =>
    coeff (50 * n + 23) mockThetaSigma)) ≡
    coeff i (qEulerProduct 2 * qEulerProduct 6 ^ 2) [ZMOD 2] := by
  simpa using (mockThetaSigma_congruences_mod_two 5 1 (by decide) five_nonsquare).1 i

-- The second noncentral row at p = 5 and α = 0 has residue 43 modulo 50.
example (n : ℕ) : coeff (50 * n + 43) mockThetaSigma ≡ 0 [ZMOD 2] := by
  have h := (mockThetaSigma_congruences_mod_two 5 0 (by decide) five_nonsquare).2
    2 n (by decide) (by decide)
  norm_num [Nat.add_assoc] at h
  exact h

end MathlibExtTest.NumberTheory.MockThetaCoefficientsMockThetaSigmaCongruencesModTwo
