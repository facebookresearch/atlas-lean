/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GameTheory.QuadraticScoringRule
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.NormNum

/-!
# Tests for the range of the quadratic scoring rule

* Two outcomes, report $(3/4, 1/4)$: the quadratic score of the first outcome is $7/8$, which lies
  in $[-1, 1]$.
* Two outcomes: the sure report on the first outcome scores $1$ there and $-1$ at the second.
* Three outcomes: the score $0$ at the first outcome is the score of some report in the simplex.
* The rule $10 + 5S$ is strictly proper with scores in $[5, 15]$.
* A single outcome: the only report in the simplex is the sure one, and it scores $1$.

The single-outcome example assumes that the report is in the simplex; the other examples have no
hypotheses.
-/

namespace MathlibExtTest.GameTheory.QuadraticScoringRule

open MathlibExt.GameTheory.ProperScoring
open MathlibExt.GameTheory.Regret (IsSimplex isSimplex_iff)

/-- With two outcomes and the report $(3/4, 1/4)$, the quadratic score of the first outcome is
$7/8$, and it lies in $[-1, 1]$. -/
example : 2 * quadraticRule (Fin 2) ![3 / 4, 1 / 4] 0 = 7 / 8 ∧
    2 * quadraticRule (Fin 2) ![3 / 4, 1 / 4] 0 ∈ Set.Icc (-1 : ℝ) 1 := by
  refine ⟨by norm_num [quadraticRule, Fin.sum_univ_two], ?_⟩
  refine (quadraticRule_isStrictlyProper_and_range (Fin 2)).2.1 _ ?_ 0
  rw [isSimplex_iff]
  refine ⟨fun j => ?_, by norm_num [Fin.sum_univ_two]⟩
  fin_cases j <;> norm_num

/-- With two outcomes, the sure report on the first outcome has the quadratic score $1$ at the
first outcome and $-1$ at the second. -/
example : 2 * quadraticRule (Fin 2) ![1, 0] 0 = 1 ∧ 2 * quadraticRule (Fin 2) ![1, 0] 1 = -1 := by
  constructor <;> norm_num [quadraticRule, Fin.sum_univ_two]

/-- With three outcomes, the score $0$ at the first outcome is the quadratic score of some report
in the simplex. -/
example : ∃ p, IsSimplex p ∧ 2 * quadraticRule (Fin 3) p 0 = 0 :=
  (quadraticRule_isStrictlyProper_and_range (Fin 3)).2.2.1 0 1 (by decide) 0
    ⟨by norm_num, by norm_num⟩

/-- On three outcomes, the rule $10 + 5S$ is strictly proper, and its scores of reports in the
simplex lie in $[5, 15]$. -/
example : IsStrictlyProper (Fin 3) (fun p ω => 10 + 5 * (2 * quadraticRule (Fin 3) p ω)) ∧
    ∀ p, IsSimplex p → ∀ ω,
      10 + 5 * (2 * quadraticRule (Fin 3) p ω) ∈ Set.Icc (5 : ℝ) 15 := by
  obtain ⟨h1, h2, -⟩ := (quadraticRule_isStrictlyProper_and_range (Fin 3)).2.2.2 10 5
    (by norm_num)
  refine ⟨h1, fun p hp ω => ?_⟩
  have h := h2 p hp ω
  norm_num at h ⊢
  exact h

/-- With a single outcome, every report in the simplex is the sure one, and its quadratic score
is $1$. -/
example (p : Unit → ℝ) (hp : IsSimplex p) : 2 * quadraticRule Unit p () = 1 := by
  have h1 := ((isSimplex_iff p).mp hp).2
  simp only [Finset.univ_unique, Finset.sum_singleton] at h1
  simp [quadraticRule, h1]
  norm_num

end MathlibExtTest.GameTheory.QuadraticScoringRule
