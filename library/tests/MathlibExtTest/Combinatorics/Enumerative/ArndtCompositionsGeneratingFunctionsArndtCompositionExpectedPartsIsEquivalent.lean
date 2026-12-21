/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Combinatorics.Enumerative.ArndtCompositionsGeneratingFunctionsArndtCompositionExpectedPartsIsEquivalent
import Mathlib.Tactic.NormNum
import Mathlib.NumberTheory.Real.GoldenRatio

/-!
# Tests for the expected number of parts of an Arndt composition

We check the first moment and expectation at weight six and derive convergence of the expected
number of parts divided by the weight.

Source: Daniel F. Checa and José L. Ramírez, *Arndt Compositions: A Generating Functions
Approach*, INTEGERS 24 (2024), Article A35 (arXiv:2311.15388), Theorem 5.
-/

namespace MathlibExtTest.Combinatorics.Enumerative
namespace ArndtCompositionsGeneratingFunctionsArndtCompositionExpectedPartsIsEquivalent

open MetaMathlibExt

private lemma firstMoment_six : (∑ m ∈ Finset.range 7,
    (m * arndtCompositionCount (fun _ => True) 6 m : ℝ)) = 21 := by
  have h := arndtComposition_total_eq_fib.2 6 (by decide)
  have h₁ : arndtCompositionCount (fun _ => True) 6 1 = 1 := by decide
  have h₂ := arndtCompositionCount_six_two
  have h₃ := arndtCompositionCount_six_three
  have h₄ := arndtCompositionCount_six_four
  norm_num [Finset.sum_range_succ, h₁, h₂, h₃, h₄] at h
  have hz : arndtCompositionCount (fun _ => True) 6 5 = 0 ∧
      arndtCompositionCount (fun _ => True) 6 6 = 0 := by omega
  norm_num [Finset.sum_range_succ, h₁, h₂, h₃, h₄, hz.1, hz.2]

example : (∑ m ∈ Finset.range 7,
    (m * arndtCompositionCount (fun _ => True) 6 m : ℝ)) = 21 := firstMoment_six

example : (∑ m ∈ Finset.range 7,
    (m * arndtCompositionCount (fun _ => True) 6 m : ℝ)) / (Nat.fib 6 : ℝ) = 21 / 8 := by
  rw [firstMoment_six]
  norm_num

example : Filter.Tendsto
    (fun n : ℕ =>
      ((∑ m ∈ Finset.range (n + 1), (m * arndtCompositionCount (fun _ => True) n m : ℝ)) /
        (Nat.fib n : ℝ)) / n)
    Filter.atTop (nhds (3 / Real.sqrt 5 - 1)) := by
  have h := arndtComposition_expected_parts_isEquivalent.div
    (Asymptotics.IsEquivalent.refl (u := fun n : ℕ => (n : ℝ)) (l := Filter.atTop))
  have he : (fun n : ℕ => (3 / Real.sqrt 5 - 1) * n / n) =ᶠ[Filter.atTop]
      (fun _ => 3 / Real.sqrt 5 - 1) := by
    filter_upwards [Filter.eventually_ge_atTop 1] with n hn
    have hn0 : (n : ℝ) ≠ 0 := by exact_mod_cast (show n ≠ 0 by omega)
    exact mul_div_cancel_right₀ _ hn0
  exact (h.congr_right he).tendsto_const

end ArndtCompositionsGeneratingFunctionsArndtCompositionExpectedPartsIsEquivalent
end MathlibExtTest.Combinatorics.Enumerative
