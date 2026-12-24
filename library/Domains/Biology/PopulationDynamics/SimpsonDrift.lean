/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.Dynamics.ReplicatorField
public import Domains.Biology.Ecology.InverseSimpson
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Simpson drift under selection and immigration

At a fixed time and environment, the Wright–Fisher coefficients determine a drift for the
Simpson index, the reciprocal of `inverseSimpson`. The results here are pointwise identities
and inequalities for these coefficients, not assertions about sample paths or expectations.
The number `n` counts all species, including those with zero frequency.

The model and normalisation follow the ATLAS page *Simpson index under fluctuating selection
and immigration*. The bounds at equality are derived here.
-/

@[expose] public section

open Convexity Finset
open Domains.Biology.Ecology.InverseSimpson
open Domains.Biology.Dynamics.ReplicatorField
open MathlibExt.Biology.Dynamics.Replicator

namespace Domains.Biology.PopulationDynamics.SimpsonDrift

variable {n : ℕ} (x p : StdSimplex ℝ (Fin n)) (m : ℝ) (s : Fin n → ℝ)

/-- The frequency drift of species `i` is `m (pᵢ - xᵢ) + xᵢ (sᵢ - ∑ⱼ xⱼ sⱼ)` for local and
immigrant probability vectors `x` and `p` and real selection coefficients `s`. The formula
allows any real `m`; the immigration rate in the model is nonnegative. -/
noncomputable def frequencyDrift (i : Fin n) : ℝ :=
  m * (p.weights i - x.weights i) + field (fun _ => s) x.weights i

/-- At a probability vector `x`, the instantaneous covariance of species `i` and `j` is
`2 xᵢ (1 - xᵢ)` for `i = j` and `-2 xᵢ xⱼ` otherwise. -/
noncomputable def frequencyCovariance (i j : Fin n) : ℝ :=
  2 * x.weights i * ((if i = j then 1 else 0) - x.weights j)

/-- The second-order generator on the sum of squared frequencies: `∑ᵢ (2 xᵢ bᵢ + aᵢᵢ)`,
where `b` is the selection and immigration drift and `a` the instantaneous covariance.
Both frequency vectors are probability vectors; the rate and selection parameters are real. -/
noncomputable def simpsonDrift : ℝ :=
  ∑ i, (2 * x.weights i * frequencyDrift x p m s i + frequencyCovariance x i i)

/-- For local and immigrant frequencies `x` and `p`, real selection coefficients `s` and
real rate `m`, the neutral, selection and immigration terms of the Simpson drift sum to
`2 (1 - S) - 2 ∑ᵢ xᵢ sᵢ (S - xᵢ) + 2m (∑ᵢ pᵢ xᵢ - S)`.
Here `S = ∑ᵢ xᵢ²` is the reciprocal of the inverse Simpson index. -/
theorem simpsonDrift_eq :
    simpsonDrift x p m s = 2 * (1 - (inverseSimpson x)⁻¹) -
      2 * ∑ i, x.weights i * s i * ((inverseSimpson x)⁻¹ - x.weights i) +
      2 * m * ((∑ i, p.weights i * x.weights i) - (inverseSimpson x)⁻¹) := by
  have hS := (inverseSimpson_eq_iff_sum_sq_eq_inv x _).mp rfl
  let a := ∑ i, x.weights i * s i
  calc
    _ = ∑ i, (2 * (x.weights i - x.weights i ^ 2) -
        2 * (x.weights i ^ 2 * a - x.weights i * s i * x.weights i) +
        2 * m * (p.weights i * x.weights i - x.weights i ^ 2)) := by
      refine sum_congr rfl fun i _ => ?_
      simp only [frequencyDrift, field, meanFitness, frequencyCovariance, ite_true, a]
      ring
    _ = _ := by
      simp only [mul_sub, sum_add_distrib, sum_sub_distrib, ← mul_sum, ← sum_mul,
        x.total_of_fintype, hS, a]
      ring

/-- Without immigration the Simpson drift is nonnegative for any local probability vector
when every selection coefficient has absolute value at most `1/2`. The immigrant probability
vector `p` is arbitrary. -/
theorem simpsonDrift_nonneg (hs : ∀ i, |s i| ≤ 1 / 2) : 0 ≤ simpsonDrift x p 0 s := by
  let S := (inverseSimpson x)⁻¹
  have hS : S ≤ 1 := inv_le_one_of_one_le₀ (inverseSimpson_bounds x).1
  have hsq : ∑ i, x.weights i ^ 2 = S := (inverseSimpson_eq_iff_sum_sq_eq_inv x _).mp rfl
  have hsel : ∑ i, x.weights i * s i * (S - x.weights i) ≤ 1 - S := by
    calc
      _ ≤ ∑ i, x.weights i * (1 / 2 * ((1 - S) + (1 - x.weights i))) := by
        refine sum_le_sum fun i _ => ?_
        rw [mul_assoc]
        apply mul_le_mul_of_nonneg_left _ (x.weights_nonneg i)
        have hdiff : |S - x.weights i| ≤ (1 - S) + (1 - x.weights i) := by
          rw [abs_le]
          constructor <;> linarith [x.weights_apply_le_one i]
        exact (le_abs_self _).trans (by
          rw [abs_mul]
          exact mul_le_mul (hs i) hdiff (abs_nonneg _) (by norm_num))
      _ = ∑ i, ((1 - S) * x.weights i + (x.weights i - x.weights i ^ 2)) * (1 / 2) :=
        sum_congr rfl fun i _ => by ring
      _ = 1 - S := by
        rw [← sum_mul, sum_add_distrib, ← mul_sum, sum_sub_distrib, x.total_of_fintype, hsq]
        ring
  rw [simpsonDrift_eq, mul_zero, zero_mul, add_zero]
  exact sub_nonneg.mpr (mul_le_mul_of_nonneg_left hsel (by norm_num))

section TwoSpecies

variable (y q : StdSimplex ℝ (Fin 2)) (r : Fin 2 → ℝ)

/-- For two species with first frequency `u`, the Simpson index is `1 - 2u + 2u²`. -/
theorem simpson_two :
    (inverseSimpson y)⁻¹ = 1 - 2 * y.weights 0 + 2 * y.weights 0 ^ 2 := by
  rw [← (inverseSimpson_eq_iff_sum_sq_eq_inv y _).mp rfl, Fin.sum_univ_two,
    show y.weights 1 = 1 - y.weights 0 by linarith [y.total_fin_two]]
  ring

/-- For two species without immigration, the drift at frequencies `u, v` is
`2uv (2 + (r₀ - r₁)(u - v))` for any real coefficients `r₀, r₁` and any immigrant distribution. -/
theorem simpsonDrift_two :
    simpsonDrift y q 0 r = 2 * y.weights 0 * y.weights 1 *
      (2 + (r 0 - r 1) * (y.weights 0 - y.weights 1)) := by
  rw [simpsonDrift_eq, simpson_two, mul_zero, zero_mul, add_zero, Fin.sum_univ_two,
    show y.weights 1 = 1 - y.weights 0 by linarith [y.total_fin_two]]
  ring

/-- For two species without immigration, the drift is nonnegative whenever the absolute
selection difference is at most two. This includes either monodominant state. -/
theorem simpsonDrift_two_nonneg (hr : |r 0 - r 1| ≤ 2) : 0 ≤ simpsonDrift y q 0 r := by
  rw [simpsonDrift_two]
  refine mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) (y.weights_nonneg 0))
    (y.weights_nonneg 1)) ?_
  have hd : |y.weights 0 - y.weights 1| ≤ 1 := by
    rw [abs_le]
    constructor <;> linarith [y.total_fin_two, y.weights_nonneg 0, y.weights_nonneg 1]
  have h : |(r 0 - r 1) * (y.weights 0 - y.weights 1)| ≤ 2 := by
    rw [abs_mul]
    exact (mul_le_mul hr hd (abs_nonneg _) (by norm_num)).trans (by norm_num)
  linarith [(abs_le.mp h).1]

end TwoSpecies

end Domains.Biology.PopulationDynamics.SimpsonDrift
