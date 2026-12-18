/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.Analysis.Calculus.RationalCoordinateDerivatives
import Mathlib.Analysis.Analytic.Polynomial
import Mathlib.Analysis.Calculus.ContDiff.Operations

open Set MvPolynomial MetaMathlibExt RationalCoordinateDerivatives

-- Source: C¹ regularity for a denominator not identically zero is posed in Jiří Lebl,
-- Basic Analysis II, v6.3, §8.4, Exercise 8.4.7, p. 50 (https://www.jirka.org/ra/).
-- Mathlib proves this directly; the zero-denominator case has empty domain.
private theorem contDiffOn_quotient {n : ℕ} (p q : MvPolynomial (Fin n) ℝ) :
    IsOpen {x | eval x q ≠ 0} ∧
      ContDiffOn ℝ 1 (fun x => eval x p / eval x q) {x | eval x q ≠ 0} := by
  have hp : ContDiff ℝ 1 (fun x => eval x p) := (AnalyticOnNhd.eval_mvPolynomial p).contDiff
  have hq : ContDiff ℝ 1 (fun x => eval x q) := (AnalyticOnNhd.eval_mvPolynomial q).contDiff
  exact ⟨isOpen_ne_fun hq.continuous continuous_const,
    hp.contDiffOn.div hq.contDiffOn (fun _ h => h)⟩

-- A genuine pole: the open domain of x₀/x₁ excludes the entire line x₁=0.
example : IsOpen {x : Fin 2 → ℝ | x 1 ≠ 0} ∧
    ContDiffOn ℝ 1 (fun x : Fin 2 → ℝ => x 0 / x 1) {x | x 1 ≠ 0} := by
  simpa using contDiffOn_quotient (X (0 : Fin 2)) (X (1 : Fin 2))

-- No smoothness at a pole is needed; if the denominator polynomial is zero the domain is empty.
example : ContDiffOn ℝ 1 (fun x : Fin 2 → ℝ => x 0 / 0) ∅ := by
  simpa only [map_zero, eval_X, ne_eq, Set.ofPred_false, not_true_eq_false] using
    (contDiffOn_quotient (X (0 : Fin 2)) 0).2

-- Differentiation in the denominator variable at a point with negative denominator.
example : partialDeriv (fun y : Fin 2 → ℝ => y 0 / y 1 ^ 2) 1 ![3, -2] = 3 / 4 := by
  have h := partialDeriv_div_pow (X (0 : Fin 2)) (X (1 : Fin 2)) 1 1 (x := ![3, -2])
    (by norm_num)
  norm_num [pderiv_X, Pi.single_apply] at h
  exact h

-- The very same polynomial represents the repeated partial on both components of x₀≠0.
example : ∃ N : MvPolynomial (Fin 1) ℝ, ∀ x : Fin 1 → ℝ, x 0 ≠ 0 →
    partialDeriv (partialDeriv (fun y : Fin 1 → ℝ => 1 / y 0) 0) 0 x = eval x N / x 0 ^ 3 := by
  obtain ⟨N, hN⟩ := exists_numerator (1 : MvPolynomial (Fin 1) ℝ) (X 0) [0, 0]
  exact ⟨N, by simpa using hN⟩

-- With no derivatives the same representation applies, with denominator exponent one.
example : ∃ N : MvPolynomial (Fin 1) ℝ, ∀ x : Fin 1 → ℝ, x 0 ≠ 0 →
    (x 0 + 1) / x 0 = eval x N / x 0 := by
  obtain ⟨N, hN⟩ := exists_numerator (X (0 : Fin 1) + 1) (X 0) []
  refine ⟨N, fun x hx => ?_⟩
  have h := hN x (by simpa using hx)
  change eval x (X 0 + 1) / eval x (X 0) = eval x N / eval x (X 0) ^ 1 at h
  simpa only [map_add, eval_X, map_one, pow_one] using h
