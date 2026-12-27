/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GameTheory.DoublingBoundary
import Mathlib.Tactic

/-!
**Boundary, gap and infinite-tail checks.**
An exact double wins for the larger picker; exceeding it reverses the payoff. A geometric
opponent supported on all integers from nine onward gives the uniform three-point law a
full unit of expected payoff.

Source: A. R. Karlin and Y. Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' draft of 13 December 2016, Exercise 2.22, p. 54, and Appendix D, p. 351, for the
game and its reduced cycle. These boundary checks and the infinite-tail example are derived here.
-/

namespace MathlibExtTest.GameTheory.DoublingBoundary

open MathlibExt.GameTheory.DoublingBoundary

example : payoff 8 4 = 1 ∧ payoff 9 4 = -1 ∧ payoff 4 4 = 0 := by norm_num [payoff]

example : expected optimal (PMF.pure 3) = 1 / 3 ∧ expected optimal (PMF.pure 8) = 1 / 3 ∧
    expected optimal (PMF.pure 9) = 1 := by norm_num [pure_certificate]

private noncomputable def geom : PMF ℕ := by
  let w (n : ℕ) := (1 / 2 : ℝ) ^ (n + 1)
  have hw : HasSum w 1 := by
    have h := (hasSum_geometric_of_norm_lt_one (by norm_num : ‖(1 / 2 : ℝ)‖ < 1)).mul_right (1 / 2)
    simpa only [w, pow_succ, show ((1 - (1 / 2 : ℝ))⁻¹ * (1 / 2)) = 1 by norm_num] using h
  refine ⟨fun n => ENNReal.ofReal (w n), CompleteLattice.summable.hasSum_iff.mpr ?_⟩
  rw [← ENNReal.ofReal_tsum_of_nonneg (fun i => by dsimp [w]; positivity) hw.summable, hw.tsum_eq]
  norm_num

private def shift (n : ℕ) : ℕ+ := ⟨n + 9, by omega⟩

example : let q := geom.map shift
    (∀ n : ℕ, q (shift n) ≠ 0) ∧ expected optimal q = 1 := by
  let q := geom.map shift
  change (∀ n : ℕ, q (shift n) ≠ 0) ∧ expected optimal q = 1
  constructor
  · intro n; apply (q.mem_support_iff _).mp
    change shift n ∈ (geom.map shift).support
    rw [PMF.support_map]; refine ⟨n, (geom.mem_support_iff n).mpr ?_, rfl⟩
    change ENNReal.ofReal ((1 / 2 : ℝ) ^ (n + 1)) ≠ 0
    rw [ne_eq, ENNReal.ofReal_eq_zero, not_le]; positivity
  · rw [mixed_certificate]
    calc _ = ∑' i, (q i).toReal := by
           apply tsum_congr; intro i
           by_cases far : 9 ≤ i.val
           · have off : i ∉ ({1, 2, 4} : Finset ℕ+) := by
               simp only [Finset.mem_insert, Finset.mem_singleton]; rintro (rfl | rfl | rfl) <;>
                 contradiction
             simp [off, show ¬ i.val ≤ 8 by omega]
           · have empty : q i = 0 := by
               apply (q.apply_eq_zero_iff _).mpr
               change i ∉ (geom.map shift).support
               rw [PMF.support_map]; rintro ⟨n, _, rfl⟩
               exact far (by change 9 ≤ n + 9; omega)
             rw [empty]; simp
         _ = 1 := by rw [← ENNReal.tsum_toReal_eq q.apply_ne_top, q.tsum_coe, ENNReal.toReal_one]

end MathlibExtTest.GameTheory.DoublingBoundary
