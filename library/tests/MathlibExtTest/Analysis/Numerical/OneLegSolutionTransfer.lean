/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Analysis.Numerical.OneLegSolutionTransfer
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum

/-!
# Tests for transfer of one-leg solutions

The first two examples check the input relation at every shift. Each output equation
uses the transfer result. The last two tests use the witness and update projections
independently of any input sequence.
-/

open MathlibExt.Analysis.Numerical
open LinearMultistepData

-- Midpoint starts at 4 and stays at −2 after the first step.
-- The transferred trajectory starts at 1 and has the same tail.
example :
    ∃ z : ℕ → ℝ, z 0 = 1 ∧ z 1 = -2 ∧
      ∀ n, z (n + 1) - z n = 6 * ((-max (z n) 0 + -max (z (n + 1)) 0) / 2) := by
  let a : Fin 2 → ℝ := ![-1, 1]
  let b : Fin 2 → ℝ := ![1 / 2, 1 / 2]
  let f := fun x : ℝ => -max x 0
  let y := fun n : ℕ => if n = 0 then (4 : ℝ) else -2
  let z := fun n : ℕ => (∑ i, b i)⁻¹ • ∑ i, b i • y (n + i.val)
  have hy : ∀ n, (linearMultistepMethod 1 one_pos a b (by norm_num [a])
      (Or.inl (by norm_num [a]))).IsOneLegStep f 6 y n := by
    intro n
    rw [isOneLegStep_iff_coefficients]
    cases n <;> norm_num [a, b, y, f, Fin.sum_univ_succ, Fin.sum_univ_one, smul_eq_mul, max_def]
  refine ⟨z, ?_, ?_, fun n => ?_⟩
  · norm_num [z, b, y, Fin.sum_univ_two, smul_eq_mul]
  · norm_num [z, b, y, Fin.sum_univ_two, smul_eq_mul]
  · have tr : (∑ i, a i • z (n + i.val)) = (6 : ℝ) • ∑ i, b i • f (z (n + i.val)) :=
      oneLeg_to_multistep_and_trapezium_expansion.1 hy n
    norm_num [a, b, Fin.sum_univ_two, smul_eq_mul] at tr
    change z (n + 1) - z n = 6 * ((f (z n) + f (z (n + 1))) / 2)
    linear_combination tr

-- Here s = −2, the step is −1, and the field has different slopes on either side of zero.
-- The first ordinary window has both sides equal to 26. Using the input instead gives 10
-- on the left and 1 on the right.
example :
    ∃ z : ℕ → ℝ, z 0 = -1 ∧ z 1 = 6 ∧ z 2 = 0 ∧
      ∀ n, -2 * z n + 4 * z (n + 1) - 2 * z (n + 2) =
        4 * (if z n < 0 then -5 * z n else -z n / 2) -
          2 * (if z (n + 1) < 0 then -5 * z (n + 1) else -z (n + 1) / 2) := by
  let a : Fin 3 → ℝ := ![-2, 4, -2]
  let b : Fin 3 → ℝ := ![-4, 2, 0]
  let f := fun x : ℝ => if x < 0 then -5 * x else -x / 2
  let y := fun n : ℕ => if n = 0 then (1 : ℝ) else if n = 1 then 3 else 0
  let z := fun n : ℕ => (∑ i, b i)⁻¹ • ∑ i, b i • y (n + i.val)
  have hk : 0 < (2 : ℕ) := by decide
  have ha : a (Fin.last 2) ≠ 0 := by norm_num [a]
  have h₀ : a 0 ≠ 0 ∨ b 0 ≠ 0 := Or.inl (by norm_num [a])
  have hy : ∀ n, (linearMultistepMethod 2 hk a b ha h₀).IsOneLegStep f (-1) y n := by
    intro n
    refine isOneLegStep_iff_coefficients.mpr ?_
    cases n with
    | zero => norm_num [a, b, y, f, Fin.sum_univ_succ, Fin.sum_univ_one, smul_eq_mul]
    | succ n =>
      cases n <;> norm_num [a, b, y, f, Fin.sum_univ_succ, Fin.sum_univ_one, smul_eq_mul]
  refine ⟨z, ?_, ?_, ?_, fun n => ?_⟩
  · norm_num [z, b, y, Fin.sum_univ_three, smul_eq_mul]
  · norm_num [z, b, y, Fin.sum_univ_three, smul_eq_mul]
  · norm_num [z, b, y, Fin.sum_univ_three, smul_eq_mul]
  · have tr : (∑ i, a i • z (n + i.val)) = (-1 : ℝ) • ∑ i, b i • f (z (n + i.val)) :=
      oneLeg_to_multistep_and_trapezium_expansion.1 hy n
    norm_num [a, b, Fin.sum_univ_three, smul_eq_mul] at tr
    change -2 * z n + 4 * z (n + 1) - 2 * z (n + 2) = 4 * f (z n) - 2 * f (z (n + 1))
    linear_combination tr

-- The explicit one-dimensional witness plugs into the original G-stability specification.
example :
    (gStable 1 one_pos 1 ![-1, 1] ![1 / 2, 1 / 2] (by norm_num) (Or.inl (by norm_num))
      (by rw [sigma_eval_one, Fin.sum_univ_succ, Fin.sum_univ_one]; norm_num)).val := by
  exact (gStable 1 one_pos 1 _ _ _ _ _).property.mpr
    ⟨1, oneLeg_to_multistep_and_trapezium_expansion.{0}.2.2.1⟩

-- Every pair of solutions of these two implicit trapezium equations separates.
example (b c : ℝ)
    (hb : b - 1 = 6 * ((-max (1 : ℝ) 0 + -max b 0) / 2))
    (hc : c - 0 = 6 * ((-max (0 : ℝ) 0 + -max c 0) / 2)) :
    dist (1 : ℝ) 0 < dist b c := by
  have e := oneLeg_to_multistep_and_trapezium_expansion.{0}.2
  rw [(e.2.2.1 b).mp hb, (e.2.2.2.1 c).mp hc, e.2.2.2.2]
  norm_num [Real.dist_eq]
