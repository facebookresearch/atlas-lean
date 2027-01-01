/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Chemistry.Adsorption.IASTCompetitiveLangmuir
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

/-!
# Tests for IAST with equal Langmuir capacities

* A binary mixture with capacity `1`, affinities `(1, 2)` and unit fugacities: IAST has a unique
  solution, its loadings are `(1/4, 1/2)` and its fugacity selectivity is `1/2`.
* A ternary mixture: the unique solution exists for any positive data.
* The unequal-capacity witness exists.
-/

namespace DomainsTest.Chemistry.Adsorption.IASTCompetitiveLangmuir

open Domains.Chemistry.Adsorption.AdsorptionSelectivity (adsorptionSelectivity)
open Domains.Chemistry.Adsorption.IASTCompetitiveLangmuir
open Domains.Chemistry.Adsorption.IdealAdsorbedSolutionTheory (IsIASTSolution)
open Domains.Chemistry.Adsorption.LangmuirIsotherm (langmuirLoading)

/-- The main theorem for capacity `1`, affinities `(1, 2)` and unit fugacities. -/
private theorem binary :
    (∃! z : (Fin 2 → ℝ) × (Fin 2 → ℝ) × ℝ × (Fin 2 → ℝ),
      IsIASTSolution (fun i ↦ langmuirLoading 1 (![1, 2] i)) ![1, 1] z.1 z.2.1 z.2.2.1
        z.2.2.2) ∧
    ∀ x p qₜ q, IsIASTSolution (fun i ↦ langmuirLoading 1 (![1, 2] i)) ![1, 1] x p qₜ q →
      (∀ i, q i = 1 * (![1, 2] i * ![1, 1] i) / (1 + ∑ j, ![1, 2] j * ![1, 1] j)) ∧
      ∀ i j, adsorptionSelectivity (q i) (q j) (![1, 1] i) (![1, 1] j) = ![1, 2] i / ![1, 2] j :=
  isIASTSolution_langmuirLoading_competitive (by simp) one_pos
    (fun i ↦ by fin_cases i <;> norm_num) (fun i ↦ by fin_cases i <;> norm_num)

/-- The binary mixture has exactly one IAST solution. -/
example : ∃! z : (Fin 2 → ℝ) × (Fin 2 → ℝ) × ℝ × (Fin 2 → ℝ),
    IsIASTSolution (fun i ↦ langmuirLoading 1 (![1, 2] i)) ![1, 1] z.1 z.2.1 z.2.2.1 z.2.2.2 :=
  binary.1

/-- Its loadings are `1/4` and `1/2`, and its fugacity selectivity is `1/2`. -/
example (x p : Fin 2 → ℝ) (qₜ : ℝ) (q : Fin 2 → ℝ)
    (h : IsIASTSolution (fun i ↦ langmuirLoading 1 (![1, 2] i)) ![1, 1] x p qₜ q) :
    q 0 = 1 / 4 ∧ q 1 = 1 / 2 ∧ adsorptionSelectivity (q 0) (q 1) 1 1 = 1 / 2 := by
  obtain ⟨hq, hsel⟩ := binary.2 x p qₜ q h
  refine ⟨?_, ?_, ?_⟩
  · rw [hq 0]
    norm_num [Fin.sum_univ_two]
  · rw [hq 1]
    norm_num [Fin.sum_univ_two]
  · simpa using hsel 0 1

/-- A ternary mixture with any positive common capacity, affinities and fugacities has exactly one
IAST solution. -/
example {M : ℝ} (hM : 0 < M) {K f : Fin 3 → ℝ} (hK : ∀ i, 0 < K i) (hf : ∀ i, 0 < f i) :
    ∃! z : (Fin 3 → ℝ) × (Fin 3 → ℝ) × ℝ × (Fin 3 → ℝ),
      IsIASTSolution (fun i ↦ langmuirLoading M (K i)) f z.1 z.2.1 z.2.2.1 z.2.2.2 :=
  (isIASTSolution_langmuirLoading_competitive (by simp) hM hK hf).1

/-- With unequal capacities some IAST loadings are not competitive Langmuir loadings. -/
example : ∃ (M K f x p : Fin 2 → ℝ) (qₜ : ℝ) (q : Fin 2 → ℝ),
    IsIASTSolution (fun i ↦ langmuirLoading (M i) (K i)) f x p qₜ q ∧
      adsorptionSelectivity (q 0) (q 1) (f 0) (f 1) ≠ K 0 / K 1 := by
  obtain ⟨M, K, f, x, p, qₜ, q, -, -, h, -, hsel⟩ :=
    exists_isIASTSolution_langmuirLoading_ne_competitive
  exact ⟨M, K, f, x, p, qₜ, q, h, hsel⟩

end DomainsTest.Chemistry.Adsorption.IASTCompetitiveLangmuir
