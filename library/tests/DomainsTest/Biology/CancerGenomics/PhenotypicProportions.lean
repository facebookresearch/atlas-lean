/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Domains.Biology.CancerGenomics.PhenotypicProportions
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

/-!
# Tests for the phenotypic proportions of the linear multitype model

Closed checks on two phenotypes:

- the matrix with rows $(1, 2)$ and $(3, 0)$ has equal net growth rates $3$, so its proportions
  follow $\dot p = pQ$ with $Q = A - 3 I$, a rate matrix, as its off-diagonal entries are
  non-negative;
- the matrix with rows $(2, -1)$ and $(0, 1)$ has equal net growth rates $1$, and $A - I$ is not
  a rate matrix;
- the diagonal matrix with entries $1$ and $2$ has unequal net growth rates, so no $Q$ makes its
  proportions follow $\dot p = pQ$.
-/

@[expose] public section

namespace DomainsTest.Biology.CancerGenomics.PhenotypicProportions

open Domains.Biology.CancerGenomics.PhenotypicProportions
open Matrix

/-- A matrix with rows $(1, 2)$ and $(3, 0)$, whose row sums are both $3$. -/
def equalRates : Matrix (Fin 2) (Fin 2) ℝ := !![1, 2; 3, 0]

example : IsKolmogorov equalRates (equalRates - (3 : ℝ) • 1) := by
  have hk : ∀ i, ∑ j, equalRates i j = 3 := by
    intro i
    fin_cases i <;> norm_num [equalRates, Fin.sum_univ_two]
  obtain ⟨Q, hQ⟩ := (exists_isKolmogorov_iff_and_eq equalRates).1.2 ⟨3, hk⟩
  have h := (exists_isKolmogorov_iff_and_eq equalRates).2.1 Q 3 hQ hk
  rwa [h] at hQ

example : ProbabilityTheory.IsRateMatrix (equalRates - (3 : ℝ) • 1) := by
  refine (exists_isKolmogorov_iff_and_eq equalRates).2.2.2 3 (fun i j hij => ?_) (fun i => ?_)
  · fin_cases i <;> fin_cases j <;> simp_all [equalRates]
  · fin_cases i <;> norm_num [equalRates, Fin.sum_univ_two]

/-- A matrix with rows $(2, -1)$ and $(0, 1)$: equal row sums $1$, a negative off-diagonal entry. -/
def negativeRate : Matrix (Fin 2) (Fin 2) ℝ := !![2, -1; 0, 1]

example : ¬ ProbabilityTheory.IsRateMatrix (negativeRate - (1 : ℝ) • 1) := fun h => by
  have := h.nonneg_of_ne (i := 0) (j := 1) (by decide)
  norm_num [negativeRate] at this

/-- The diagonal matrix with entries $1$ and $2$, whose row sums differ. -/
def unequalRates : Matrix (Fin 2) (Fin 2) ℝ := !![1, 0; 0, 2]

example : ¬ ∃ Q, IsKolmogorov unequalRates Q := by
  rw [(exists_isKolmogorov_iff_and_eq unequalRates).1]
  rintro ⟨k, hk⟩
  have h0 := hk 0
  have h1 := hk 1
  simp [unequalRates, Fin.sum_univ_two] at h0 h1
  linarith

end DomainsTest.Biology.CancerGenomics.PhenotypicProportions
