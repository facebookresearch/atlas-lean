/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Economics.PhaseOneInflation
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

/-!
# Tests for phase-one inflation

These examples apply
`MathlibExt.Economics.PhaseOneInflationWanted.phaseOneInflation_nonneg`
to two-player markets with prices `![2, 3]` and arbitrary nonnegative allocations.
The first utility matrix has a zero entry; the second has only positive entries.
The supply equalities and the two utility lower bounds imply nonnegative inflation.

## References

Y. Ye, "A path to the Arrow–Debreu competitive market equilibrium",
Mathematical Programming, https://doi.org/10.1007/s10107-006-0065-5, Section 3.2,
systems (19)–(20), Lemma 1 and its proof, pp. 19–20 of the author's manuscript
dated February 20, 2004, revised July 15, 2005; published pagination was not checked.
-/

@[expose] public section

namespace DomainsTest.Economics.PhaseOneInflation

example (x : Fin 2 → Fin 2 → ℝ) (θ : ℝ)
    (hx : ∀ i j, 0 ≤ x i j)
    (hsupply : ∀ j, ∑ i, x i j = 1 + θ)
    (h0 : 2 ≤ 2 * x 0 0) (h1 : 3 ≤ x 1 0 + 3 * x 1 1) : 0 ≤ θ := by
  refine MathlibExt.Economics.PhaseOneInflationWanted.phaseOneInflation_nonneg
    ![![2, 0], ![1, 3]] x ![2, 3] θ ?_ ?_ ?_ hx ?_ hsupply ?_
  · intro i j
    fin_cases i <;> fin_cases j <;> norm_num
  · intro i
    fin_cases i
    · exact ⟨0, by norm_num⟩
    · exact ⟨1, by norm_num⟩
  · intro j
    fin_cases j
    · exact ⟨0, by norm_num⟩
    · exact ⟨1, by norm_num⟩
  · intro i
    fin_cases i <;> norm_num
  · intro i j hij
    fin_cases i <;> fin_cases j
    · simpa [Fin.sum_univ_two] using h0
    · norm_num at hij
    · calc
        _ ≤ (3 : ℝ) := by norm_num
        _ ≤ _ := by simpa [Fin.sum_univ_two] using h1
    · simpa [Fin.sum_univ_two] using h1

example (x : Fin 2 → Fin 2 → ℝ) (θ : ℝ)
    (hx : ∀ i j, 0 ≤ x i j)
    (hsupply : ∀ j, ∑ i, x i j = 1 + θ)
    (h0 : 2 ≤ 2 * x 0 0 + x 0 1) (h1 : 3 ≤ x 1 0 + 3 * x 1 1) : 0 ≤ θ := by
  refine MathlibExt.Economics.PhaseOneInflationWanted.phaseOneInflation_nonneg
    ![![2, 1], ![1, 3]] x ![2, 3] θ ?_ ?_ ?_ hx ?_ hsupply ?_
  · intro i j
    fin_cases i <;> fin_cases j <;> norm_num
  · intro i
    fin_cases i
    · exact ⟨0, by norm_num⟩
    · exact ⟨1, by norm_num⟩
  · intro j
    fin_cases j
    · exact ⟨0, by norm_num⟩
    · exact ⟨1, by norm_num⟩
  · intro i
    fin_cases i <;> norm_num
  · intro i j _
    fin_cases i <;> fin_cases j
    · simpa [Fin.sum_univ_two] using h0
    · calc
        _ ≤ (2 : ℝ) := by norm_num
        _ ≤ _ := by simpa [Fin.sum_univ_two] using h0
    · calc
        _ ≤ (3 : ℝ) := by norm_num
        _ ≤ _ := by simpa [Fin.sum_univ_two] using h1
    · simpa [Fin.sum_univ_two] using h1

end DomainsTest.Economics.PhaseOneInflation
