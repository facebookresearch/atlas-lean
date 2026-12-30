/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Analysis.Polynomial.DividedDifferencesDerivative
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.ComputeDegree
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.Calculus.Deriv.Pow

/-!
# Tests for divided differences and derivatives

For `f t = t ^ 2` at the nodes `0, 1, 2`, the divided difference is the leading coefficient `1`,
computed independently from the characterization in `Lagrange.dividedDifferences`. The theorem
applies to these nodes, and its conclusion then reads `1 = f'' ξ / 2!`.

For `f t = t ^ 3` at the same nodes, the divided difference is `3`, the coefficient of `X ^ 2` in
the interpolating polynomial `3 X ^ 2 - 2 X`. Here `f'' ξ / 2! = 3 ξ`, so the point given by the
theorem is `ξ = 1`.
-/

open Finset Polynomial Lagrange

namespace DividedDifferencesDerivativeTests

private noncomputable def y : Fin 3 → ℝ := ![0, 1, 2]

private lemma hy : Function.Injective y := by
  intro i j h
  fin_cases i <;> fin_cases j <;> first | rfl | (norm_num [y] at h)

private lemma dividedDifferences_sq :
    (dividedDifferences y hy (fun t => t ^ 2)).val (Fin.last 2) = 1 := by
  rw [(dividedDifferences y hy (fun t => t ^ 2)).2.1 (Fin.last 2) (X ^ 2)
    (by rw [degree_X_pow]; simp) (fun i _ => by simp)]
  simp

/-- The hypotheses hold for `t ↦ t ^ 2` at `0, 1, 2`, and the conclusion is `1 = f'' ξ / 2`. -/
example : ∃ ξ ∈ Set.Ioo (univ.inf' univ_nonempty y) (univ.sup' univ_nonempty y),
    (1 : ℝ) = iteratedDeriv 2 (fun t : ℝ => t ^ 2) ξ / (Nat.factorial 2 : ℝ) := by
  have h := exists_dividedDifferences_last_eq_iteratedDeriv (n := 2) (by norm_num) y hy
    (f := fun t : ℝ => t ^ 2) (ContDiff.contDiffOn (ContDiff.pow contDiff_id 2))
  rwa [dividedDifferences_sq] at h

private lemma dividedDifferences_cube :
    (dividedDifferences y hy (fun t => t ^ 3)).val (Fin.last 2) = 3 := by
  rw [(dividedDifferences y hy (fun t => t ^ 3)).2.1 (Fin.last 2) (C 3 * X ^ 2 - C 2 * X)
    (by compute_degree!) (fun i _ => by fin_cases i <;> norm_num [y])]
  simp

/-- For `t ↦ t ^ 3` at `0, 1, 2`, the theorem gives a point `ξ` with `3 = 3 ξ`, so `ξ = 1`. -/
example : ∃ ξ ∈ Set.Ioo (univ.inf' univ_nonempty y) (univ.sup' univ_nonempty y), ξ = 1 := by
  obtain ⟨ξ, hξ, h⟩ := exists_dividedDifferences_last_eq_iteratedDeriv (n := 2) (by norm_num) y hy
    (f := fun t : ℝ => t ^ 3) (ContDiff.contDiffOn (ContDiff.pow contDiff_id 3))
  rw [dividedDifferences_cube] at h
  have hd : iteratedDeriv 2 (fun t : ℝ => t ^ 3) ξ = 6 * ξ := by
    rw [iteratedDeriv_succ, iteratedDeriv_one]
    have h1 : deriv (fun t : ℝ => t ^ 3) = fun t => 3 * t ^ 2 := by
      ext t
      simp
    rw [h1]
    simp
    ring
  rw [hd] at h
  refine ⟨ξ, hξ, ?_⟩
  norm_num [Nat.factorial] at h
  linarith

end DividedDifferencesDerivativeTests
