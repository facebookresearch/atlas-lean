/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.HurwitzNormCountAsymptotic
import Mathlib.Tactic.NormNum

/-!
# The odd-norm specialization

Excluding even norms changes the leading coefficient from `π²` to `3π²/4`.
-/

private abbrev hurwitz := Set.ofPred fun q : Quaternion ℚ =>
  (∃ a b c d : ℤ,
    q.re = (a : ℚ) ∧ q.imI = (b : ℚ) ∧ q.imJ = (c : ℚ) ∧ q.imK = (d : ℚ)) ∨
  (∃ a b c d : ℤ,
    q.re = (a : ℚ) + 1 / 2 ∧ q.imI = (b : ℚ) + 1 / 2 ∧
      q.imJ = (c : ℚ) + 1 / 2 ∧ q.imK = (d : ℚ) + 1 / 2)

example : ∃ C : ℝ, ∀ N : ℕ, 2 ≤ N →
    |((Set.ofPred fun q : Quaternion ℚ => q ∈ hurwitz ∧
        ∃ n : ℕ, Quaternion.normSq q = n ∧ 0 < n ∧ n ≤ N ∧ n.Coprime 2).ncard : ℝ) -
      Real.pi ^ 2 * (N : ℝ) ^ 2 * (3 / 4)| ≤ C * N * Real.log N := by
  obtain ⟨C, h⟩ := MetaMathlibExt.card_hurwitz_norm_le_asymptotic.2 2 (by decide)
  refine ⟨C, fun N hN => ?_⟩
  have ht : Nat.totient (2 * 2) = 2 := by decide
  have hp : Nat.primeFactors 2 = {2} := Nat.prime_two.primeFactors
  simpa only [ht, hp, Finset.prod_singleton, Nat.cast_ofNat, div_self (by norm_num : (2 : ℝ) ≠ 0),
    mul_one, show (1 - 1 / (2 : ℝ) ^ 2) = 3 / 4 by norm_num] using h N hN
