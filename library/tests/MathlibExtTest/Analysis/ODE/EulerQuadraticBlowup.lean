/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Analysis.ODE.EulerQuadraticBlowup
import MathlibExt.Analysis.ODE.RungeKutta

open Filter Set Topology MathlibExt.Analysis.ODE MathlibExt.Analysis.ODE.RungeKutta

namespace MathlibExtTest.Analysis.ODE.EulerQuadraticBlowup

-- The Euler iterates of size `1` for `y' = y ^ 2 / 3` from `Y 0 = 1`: each is a θ-method step with
-- `θ = 0`, so the theorem gives `Y 2` and `Y 3`.
example : Nat.rec (motive := fun _ => ℝ) 1 (fun _ y => y + y ^ 2 / 3) 2 = 52 / 27 ∧
    Nat.rec (motive := fun _ => ℝ) 1 (fun _ y => y + y ^ 2 / 3) 3 = 6916 / 2187 :=
  euler_iterates_quadratic_blowup (Y := fun j => Nat.rec (motive := fun _ => ℝ) 1
    (fun _ y => y + y ^ 2 / 3) j) rfl fun j => by
    rw [MetaMathlibExt.ODE.isThetaStep_zero_iff]
    simp

-- The same step is the Runge–Kutta step with the Euler tableau.
example (Y : ℕ → ℝ) (j : ℕ) (hY : Y (j + 1) = Y j + Y j ^ 2 / 3) :
    rkStep eulerRK (fun _ y => y ^ 2 / 3) (j : ℝ) (Y j) 1 = Y (j + 1) := by
  rw [euler_step, hY]
  simp

-- The solution starts at `1` and has the value `3` at `2`; the Euler iterate there is `29 / 27`
-- lower.
example : (fun x : ℝ => 3 / (3 - x)) 0 = 1 ∧ (fun x : ℝ => 3 / (3 - x)) 2 = 3 ∧
    (fun x : ℝ => 3 / (3 - x)) 2 - 52 / 27 = 29 / 27 := by
  obtain ⟨-, h0, h2⟩ := hasDerivAt_quadratic_blowup_solution
  refine ⟨h0, h2, ?_⟩
  rw [h2]
  norm_num

-- The solution on `[0, 3)` is the only one there: applied to the formula itself, uniqueness
-- returns it.
example (x : ℝ) (hx : x ∈ Ico (0 : ℝ) 3) : (fun x : ℝ => 3 / (3 - x)) x = 3 / (3 - x) :=
  eq_quadratic_blowup_solution le_rfl (by norm_num)
    (fun t ht => hasDerivAt_quadratic_blowup_solution.1 t ht.2) x hx

-- The third iterate is a finite number, yet no solution has a value at `3`.
example : Nat.rec (motive := fun _ => ℝ) 1 (fun _ y => y + y ^ 2 / 3) 3 = 6916 / 2187 ∧
    ¬∃ y : ℝ → ℝ, y 0 = 1 ∧ ∀ x ∈ Icc (0 : ℝ) 3, HasDerivAt y (y x ^ 2 / 3) x :=
  ⟨(euler_iterates_quadratic_blowup (Y := fun j => Nat.rec (motive := fun _ => ℝ) 1
    (fun _ y => y + y ^ 2 / 3) j) rfl fun j => by
      rw [MetaMathlibExt.ODE.isThetaStep_zero_iff]
      simp).2, not_exists_quadratic_blowup_solution_Icc⟩

-- Near `3` the solution exceeds every bound.
example : ∀ᶠ x in 𝓝[<] (3 : ℝ), 1000 ≤ 3 / (3 - x) :=
  tendsto_quadratic_blowup_solution.eventually_ge_atTop 1000

-- The page's statement gives `y 2 = 3` for every solution on `[0, 3)`.
example {y : ℝ → ℝ} (hy0 : y 0 = 1) (hy : ∀ x ∈ Ico (0 : ℝ) 3, HasDerivAt y (y x ^ 2 / 3) x) :
    y 2 = 3 :=
  ((finite_euler_iterate_at_quadratic_blowup (Y := fun j => Nat.rec (motive := fun _ => ℝ) 1
    (fun _ y => y + y ^ 2 / 3) j) rfl fun j => by
      rw [MetaMathlibExt.ODE.isThetaStep_zero_iff]
      simp).2.2.2.1 y hy0 hy).1

end MathlibExtTest.Analysis.ODE.EulerQuadraticBlowup
