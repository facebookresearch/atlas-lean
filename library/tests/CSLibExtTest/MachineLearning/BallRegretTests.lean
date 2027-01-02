/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.MachineLearning.BallRegret
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Tactic

/-!
# Tests for the exact price of linear losses on a ball

* No rounds: the least guaranteed regret is $0$.
* The plane: its standard basis is orthonormal, so that with $D = G = 1$ and $T = 4$ rounds the
  least guaranteed regret is exactly $2$, and the potential strategy guarantees it.
* Radius $3$, losses of norm at most $2$ and $T = 9$ rounds in the plane: the least guaranteed
  regret is $18$.
* The potential strategy on the line with $D = G = 1$ and $T = 2$: against the losses $1, 1$ its
  regret is $2 - 1/\sqrt{2}$, larger than the value $1$ of the line, and at most $\sqrt{2}$.
* The strategy $x_0 = 0$, $x_1 = -g_0$ on the line has regret exactly $1$ against the losses
  $1, 1$ and against the losses $1, -1$.
* A randomized strategy with one draw, a Dirac measure, in the plane: some losses of norm $1$ give
  mean regret at least $\sqrt{3}$ in three rounds.

Every hypothesis is proved.
-/

open Cslib.MachineLearning.BallRegret MeasureTheory

namespace CSLibExtTest.MachineLearning.BallRegret

-- The standard basis of the plane is orthonormal.
theorem orthonormal_plane : Orthonormal ℝ (EuclideanSpace.basisFun (Fin 2) ℝ) :=
  (EuclideanSpace.basisFun (Fin 2) ℝ).orthonormal

-- No rounds: the least guaranteed regret is `0`.
example : IsLeast {c : ℝ | ∃ A : Strategy (EuclideanSpace ℝ (Fin 2)),
    ∀ g : Fin 0 → EuclideanSpace ℝ (Fin 2), (∀ t, ‖g t‖ ≤ 1) → regret 1 A g ≤ c} 0 := by
  simpa using isLeast_guaranteedRegret zero_le_one zero_le_one orthonormal_plane 0

-- The plane, `D = G = 1`, `T = 4` rounds: the least guaranteed regret is `2`.
example : IsLeast {c : ℝ | ∃ A : Strategy (EuclideanSpace ℝ (Fin 2)),
    ∀ g : Fin 4 → EuclideanSpace ℝ (Fin 2), (∀ t, ‖g t‖ ≤ 1) → regret 1 A g ≤ c} 2 := by
  have h := isLeast_guaranteedRegret zero_le_one zero_le_one orthonormal_plane 4
  have h4 : √(4 : ℝ) = 2 := by
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  simpa [h4] using h

-- The potential strategy guarantees the regret `2` in `T = 4` rounds in the plane.
example (g : Fin 4 → EuclideanSpace ℝ (Fin 2)) (hg : ∀ t, ‖g t‖ ≤ 1) :
    regret 1 (potentialStrategy 1 1 4) g ≤ 2 := by
  have h := (regret_potentialStrategy_le zero_le_one 1 4).2 g hg
  have h4 : √(4 : ℝ) = 2 := by
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  simpa [h4] using h

-- Radius `3`, losses of norm at most `2`, nine rounds: the least guaranteed regret is `18`.
example : IsLeast {c : ℝ | ∃ A : Strategy (EuclideanSpace ℝ (Fin 2)),
    ∀ g : Fin 9 → EuclideanSpace ℝ (Fin 2), (∀ t, ‖g t‖ ≤ 2) → regret 3 A g ≤ c} 18 := by
  have h := isLeast_guaranteedRegret (by norm_num : (0 : ℝ) ≤ 3) (by norm_num : (0 : ℝ) ≤ 2)
    orthonormal_plane 9
  have h9 : √(9 : ℝ) = 3 := by
    rw [show (9 : ℝ) = 3 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  simp only [Nat.cast_ofNat, h9] at h
  norm_num at h
  exact h

-- The potential strategy on the line, `D = G = 1`, two rounds, losses `1, 1`: regret
-- `2 - 1/√2`.
example : regret 1 (potentialStrategy 1 1 2) ![(1 : ℝ), 1] = 2 - 1 / √2 := by
  rw [regret_eq zero_le_one, Fin.sum_univ_two, Fin.sum_univ_two]
  simp [play, potentialStrategy]
  ring

-- This regret is larger than the value `1` of the line and at most `√2`.
example : 1 < 2 - 1 / √(2 : ℝ) ∧ 2 - 1 / √(2 : ℝ) ≤ √2 := by
  have h2 : (1 : ℝ) < √2 := (isLeast_guaranteedRegret_real_two).2.2
  have hs : √(2 : ℝ) * √2 = 2 := Real.mul_self_sqrt (by norm_num)
  have hpos : 0 < √(2 : ℝ) := by positivity
  constructor
  · rw [lt_sub_iff_add_lt, ← lt_sub_iff_add_lt', div_lt_iff₀ hpos]
    linarith
  · rw [sub_le_iff_le_add, ← sub_le_iff_le_add', le_div_iff₀ hpos]
    nlinarith

-- The strategy `x₀ = 0`, `x₁ = -g₀` has regret `1` against the losses `1, 1`.
example : regret 1 negSumStrategy ![(1 : ℝ), 1] = 1 := by
  rw [regret_eq zero_le_one, Fin.sum_univ_two, Fin.sum_univ_two]
  simp [play, negSumStrategy]
  norm_num

-- The strategy `x₀ = 0`, `x₁ = -g₀` has regret `1` against the losses `1, -1`.
example : regret 1 negSumStrategy ![(1 : ℝ), -1] = 1 := by
  rw [regret_eq zero_le_one, Fin.sum_univ_two, Fin.sum_univ_two]
  simp [play, negSumStrategy]

-- A randomized strategy with one draw: some losses of norm `1` give mean regret at least `√3`.
example : ∃ g : Fin 3 → EuclideanSpace ℝ (Fin 2), (∀ t, ‖g t‖ = 1) ∧
    √3 ≤ ∫ ω, regret 1 ((fun _ : Unit => potentialStrategy 1 1 3) ω) g ∂(Measure.dirac ()) := by
  have h := exists_integral_regret_ge (Measure.dirac ())
    (fun _ : Unit => (potentialStrategy 1 1 3 : Strategy (EuclideanSpace ℝ (Fin 2))))
    (fun t h => integrable_const _) zero_le_one zero_le_one orthonormal_plane 3
  simpa using h

end CSLibExtTest.MachineLearning.BallRegret
