/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.FunctionField.HFreeMoments
import Mathlib.Algebra.Field.ZMod
import Mathlib.RingTheory.UniqueFactorizationDomain.Multiplicity

/-!
# Tests for moments of prime multiplicities

Check the degree-zero slice, a repeated prime, and the smallest possible pair `k < h`.
-/

open Filter Polynomial UniqueFactorizationMonoid MetaMathlibExt

namespace MathlibExtTest.NumberTheory.FunctionField.HFreeMoments

example (F : Type*) [Field F] [Fintype F] [DecidableEq F] (h k : ℕ) :
    hFreeMoment F h k 2 0 = 0 := by
  classical
  unfold hFreeMoment
  apply div_eq_zero_iff.mpr
  left
  apply Finset.sum_eq_zero
  intro f hf
  have hf' := (Finset.mem_filter.mp hf).1
  simp [fixedDegreeMonic] at hf'
  subst f
  simp [omegaMult, normalizedFactors_one]

example (F : Type*) [Field F] : omegaMult F 2 (X ^ 2) = 1 := by
  classical
  simp [omegaMult, normalizedFactors_pow, normalizedFactors_irreducible irreducible_X,
    monic_X.normalize_eq_self, two_smul, Finset.filter_singleton]

example :
    (fun n : ℕ => hFreeMoment (ZMod 2) 3 2 2 n -
      (hFreeOmegaMultSum (ZMod 2) 3 2 ^ 2 - hFreeOmegaMultSqSum (ZMod 2) 3 2 +
        hFreeOmegaMultSum (ZMod 2) 3 2)) =O[atTop]
      (fun n : ℕ => (2 : ℝ) ^ (-(n : ℝ) / 4)) := by
  have he (n : ℕ) : (n : ℝ) / 2 - n + 1 / 4 * n = -(n : ℝ) / 4 := by ring
  simpa only [ZMod.card, Nat.cast_ofNat, he] using
    omegaMult_hFree_secondMoment_asymptotic (ZMod 2) 3 2 (by decide) (by decide) (1 / 4)
      (by norm_num)

end MathlibExtTest.NumberTheory.FunctionField.HFreeMoments
