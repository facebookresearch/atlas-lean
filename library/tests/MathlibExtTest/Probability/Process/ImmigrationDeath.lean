/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Probability.Process.ImmigrationDeath

/-!
# Tests for the immigration–death chain

Concrete values of `ProbabilityTheory.immigrationDeathLaw`, a family that is not a solution of
`ProbabilityTheory.IsImmigrationDeathForward`, and the uniqueness theorem applied to a solution
known only through its hypotheses.
-/

open ProbabilityTheory Real Finset
open scoped Nat

namespace MathlibExtTest.Probability.Process.ImmigrationDeath

/-- Started empty, the weights are the Poisson weights with parameter `ν = (κ / γ)(1 - e^{-γ t})`
at every time. -/
example (κ γ t : ℝ) (n : ℕ) :
    immigrationDeathLaw κ γ 0 t n =
      exp (-(κ / γ * (1 - exp (-(γ * t))))) * (κ / γ * (1 - exp (-(γ * t)))) ^ n / n ! := by
  rw [immigrationDeathLaw, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk,
    Finset.sum_eq_single 0]
  · simp [StatMech.Percolation.binomialOffspringPMF]
  · intro k _ hk
    simp [StatMech.Percolation.binomialOffspringPMF,
      Nat.choose_eq_zero_of_lt (Nat.pos_of_ne_zero hk)]
  · simp

-- With `γ = 1` and `t = log 2` the survival probability `e^{-γ t}` is `1 / 2`.
private lemma exp_neg_one_mul_log_two : exp (-(1 * Real.log 2)) = 1 / 2 := by
  rw [one_mul, exp_neg, exp_log two_pos, one_div]

/-- With `κ = 2`, `γ = 1`, `m₀ = 1` and `t = log 2`, so that `q = 1 / 2` and `ν = 1`, the weight of
the empty state is `(1 - q) e^{-ν} = e^{-1} / 2`, and that of the state `1` is
`q e^{-ν} + (1 - q) ν e^{-ν} = e^{-1}`. -/
example : immigrationDeathLaw 2 1 1 (Real.log 2) 0 = exp (-1) / 2 ∧
    immigrationDeathLaw 2 1 1 (Real.log 2) 1 = exp (-1) := by
  constructor
  · simp only [immigrationDeathLaw, exp_neg_one_mul_log_two,
      StatMech.Percolation.binomialOffspringPMF]
    norm_num
    ring
  · simp only [immigrationDeathLaw, exp_neg_one_mul_log_two,
      StatMech.Percolation.binomialOffspringPMF]
    norm_num [Finset.Nat.antidiagonal_succ]
    ring

/-- The point mass at `0`, held constant, does not solve the forward equations with immigration
rate `1`: the flow out of the state `0` is `-1`. -/
example : ¬ IsImmigrationDeathForward 1 1 0 (fun _ n => if n = 0 then 1 else 0) := by
  intro h
  have hd := (h.hasDerivWithinAt 0 1 zero_le_one).hasDerivAt (Ici_mem_nhds one_pos)
  have := hd.unique (hasDerivAt_const (1 : ℝ) (1 : ℝ))
  norm_num [immigrationDeathFlow] at this

/-- Any solution of the forward equations with `κ = 2`, `γ = 1` and `m₀ = 1` whose values are
bounded by `1` has the weight `e^{-1} / 2` at the empty state at time `log 2`. -/
example (p : ℝ → ℕ → ℝ) (hp : IsImmigrationDeathForward 2 1 1 p)
    (hb : ∀ t n, 0 ≤ t → |p t n| ≤ 1) : p (Real.log 2) 0 = exp (-1) / 2 := by
  rw [hp.eq_immigrationDeathLaw one_pos hb (Real.log_nonneg one_le_two)]
  simp only [immigrationDeathLaw, exp_neg_one_mul_log_two,
    StatMech.Percolation.binomialOffspringPMF]
  norm_num
  ring

/-- The weights themselves solve the forward equations, and their generating function at `z = 0`
is the weight of the empty state, `(1 - e^{-γ t})^{m₀} e^{-ν}`. -/
example (κ : ℝ) (m₀ : ℕ) (t : ℝ) :
    IsImmigrationDeathForward κ 1 m₀ (immigrationDeathLaw κ 1 m₀) ∧
      (immigrationDeathLaw κ 1 m₀ t 0 : ℂ) =
        (1 - exp (-(1 * t))) ^ m₀ * Complex.exp (-(κ / 1 * (1 - exp (-(1 * t))))) := by
  refine ⟨isImmigrationDeathForward_immigrationDeathLaw one_ne_zero κ m₀, ?_⟩
  have h := (hasSum_immigrationDeathLaw_mul_pow κ 1 m₀ t 0).tsum_eq
  rw [tsum_eq_single 0 (fun n hn => by simp [zero_pow hn])] at h
  simpa [sub_eq_add_neg, mul_comm] using h

end MathlibExtTest.Probability.Process.ImmigrationDeath
