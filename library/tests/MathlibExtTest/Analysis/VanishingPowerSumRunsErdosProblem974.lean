/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Analysis.VanishingPowerSumRunsErdosProblem974
import Mathlib.Algebra.BigOperators.Fin

/-!
# Short runs of vanishing power sums

Test the empty run, two non-antipodal points and a repeated point.
-/

open MathlibExt.Analysis.TuranRuns
open MathlibExt.Analysis.VanishingPowerSumRunsErdosProblem974Wanted

-- Empty runs include the start zero.
example : IsTuranConfiguration (fun _ : Fin 1 => (1 : ℂ)) := by
  refine configuration_of_two_runs (n := 0) (k := 0) (l := 1) rfl ?_ ?_ Nat.zero_lt_one
  · intro j hj
    omega
  · intro j hj
    omega

-- Two singleton polygons need not be antipodal. The starts are 2 and 6.
private noncomputable def pair (i : Fin 2) : ℂ := if i = 0 then 1 else Complex.I

example : IsTuranConfiguration pair := by
  refine configuration_of_two_runs (n := 1) (k := 2) (l := 6) (by simp [pair]) ?_ ?_ (by decide)
  · intro j hj
    have : j = 0 := by omega
    simp [this, Fin.sum_univ_two, pair, Complex.I_sq]
  · intro j hj
    have : j = 0 := by omega
    have h6 : Complex.I ^ 6 = -1 := by
      rw [show 6 = 4 + 2 by rfl, pow_add, Complex.I_pow_four, Complex.I_sq, one_mul]
    simp [this, Fin.sum_univ_two, pair, h6]

-- A repeated value obstructs even one run.
example (k : ℕ) : ¬ Run (n := 1) (fun _ => (1 : ℂ)) k := by
  intro h
  have hinj := injective_of_run rfl h
  have he : (0 : Fin 2) = 1 := hinj rfl
  exact zero_ne_one he
