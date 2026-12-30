/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Tactic
import MathlibExt.NumberTheory.UpperDensityUnitSumErdosProblem298

/-!
# Tests for unit sums in sets of positive upper density

`MathlibExt.NumberTheory.UpperDensityUnitSumErdosProblem298Wanted.positiveUpperDensityHasUnitSum_holds`
is applied to the positive multiples of `7`, a set of density `1/7`.
-/

namespace MathlibExtTest.NumberTheory.UpperDensityUnitSumErdosProblem298

open MathlibExt.NumberTheory.UpperDensityUnitSumErdosProblem298Wanted

/-- The positive multiples of `7` up to `N` number `N / 7`. -/
private theorem ncard_multiples_seven (N : ℕ) :
    ({n : ℕ | 7 ∣ n ∧ 0 < n} ∩ Set.Icc 1 N).ncard = N / 7 := by
  have h : {n : ℕ | 7 ∣ n ∧ 0 < n} ∩ Set.Icc 1 N = ((Finset.Ioc 0 N).filter (7 ∣ ·) : Set ℕ) := by
    ext n
    simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, Set.mem_Icc, Finset.coe_filter,
      Finset.mem_Ioc]
    omega
  rw [h, Set.ncard_coe_finset, Nat.Ioc_filter_dvd_card_eq_div]

/-- Some finite set of positive multiples of `7` has reciprocal sum `1`. -/
example : ∃ S : Finset ℕ, (∀ n ∈ S, 7 ∣ n ∧ 0 < n) ∧ ∑ n ∈ S, (1 : ℚ) / n = 1 := by
  have hdens : ∃ δ : ℝ, 0 < δ ∧ ∃ᶠ N : ℕ in Filter.atTop,
      δ * N ≤ ({n : ℕ | 7 ∣ n ∧ 0 < n} ∩ Set.Icc 1 N).ncard := by
    refine ⟨1 / 8, by norm_num, (Filter.eventually_ge_atTop 56).frequently.mono fun N hN => ?_⟩
    rw [ncard_multiples_seven]
    have h1 : N < 7 * (N / 7) + 7 := by omega
    have h2 : (N : ℝ) < 7 * ((N / 7 : ℕ) : ℝ) + 7 := by exact_mod_cast h1
    have h3 : (56 : ℝ) ≤ N := by exact_mod_cast hN
    linarith
  obtain ⟨S, hS, hsum⟩ := positiveUpperDensityHasUnitSum_holds {n : ℕ | 7 ∣ n ∧ 0 < n}
    (by simp) hdens
  exact ⟨S, fun n hn => hS hn, hsum⟩

#print axioms positiveUpperDensityHasUnitSum_holds

end MathlibExtTest.NumberTheory.UpperDensityUnitSumErdosProblem298
