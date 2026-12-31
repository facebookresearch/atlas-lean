/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Dynamics.EquivariantCenterPeriodFunction
import MathlibExt.Dynamics.EquivariantPeriod.Comparison
import MathlibExt.Dynamics.EquivariantPeriod.Flow
import MathlibExt.Dynamics.EquivariantPeriod.Monotonicity
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Regression tests for the period comparison

The tests cover both sides of the invariant line, the angular speed and
the sharp range of the scalar comparison. The final application uses
the original definition of a minimal period.
-/

namespace EquivariantCenterPeriodTest

open MathlibExt.Dynamics.EquivariantCenterPeriodFunctionAMR46Problem0016Wanted
open MathlibExt.Dynamics.EquivariantPeriod

-- The point -i lies on the other side of the separating line for n = k = 1.
example : -Complex.I ∉ periodAnnulus 1 1 := by
  intro h
  have hp := U_pos_of_mem_periodAnnulus one_pos one_pos h
  norm_num [U, W, a, m] at hp

-- The initial condition z = 1 gives an explicit amplitude and a lower bound on phase speed.
example {x : ℝ → ℂ} (hx : IsSolution 1 1 x) (h0 : x 0 = 1) :
    ∃ θ : ℝ → ℝ, StrictMono θ ∧ ∀ t : ℝ,
      3 / 4 < deriv θ t ∧ ‖x t‖ ^ 3 = U 1 1 (x t) ^ ((3 : ℝ) / 4) := by
  have hU : U 1 1 1 = 1 := by norm_num [U, W, a, m]
  have hA : A 1 1 1 = 4 := by norm_num [A, a, m, hU]
  have ha : a 1 1 = 1 / 4 := by norm_num [a, m]
  obtain ⟨θ, hθ⟩ := exists_phase one_pos one_pos hx h0 one_ne_zero
    (show 0 < U 1 1 1 by rw [hU]; exact one_pos)
  have hθ' (t : ℝ) : 3 / 4 < deriv θ t := by
    rw [(hθ t).1.deriv, ha]
    linarith only [(hθ t).2.2.1]
  refine ⟨θ, strictMono_of_deriv_pos (fun t => lt_trans (by norm_num) (hθ' t)),
    fun t => ⟨hθ' t, ?_⟩⟩
  have he := (hθ t).2.2.2.1
  rw [ha, hA] at he
  norm_num [m] at he
  exact he

private noncomputable def value (a x : ℝ) : ℝ :=
  (1 + x) ^ a / (1 + a * x) * (1 - a * (1 - a) * (x / (1 + a * x)) ^ 2)

-- The ratio (1+p)/(1+v) is 64. The bracket at p is strictly negative.
example : 1 - (1 / 3 : ℝ) * (1 - 1 / 3) * ((63 / 5) / (1 + 1 / 3 * (63 / 5))) ^ 2 < 0 ∧
    value (1 / 3) (63 / 5) < value (1 / 3) (-63 / 80) := by
  refine ⟨by norm_num, ?_⟩
  unfold value
  refine paired_lt (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) ?_
  have hpow : ((1 : ℝ) + 63 / 5) ^ (1 - 1 / 3 : ℝ) =
      16 * ((1 : ℝ) + -63 / 80) ^ (1 - 1 / 3 : ℝ) := by
    rw [show (1 : ℝ) + 63 / 5 = 4 ^ 3 * (1 + -63 / 80) by norm_num,
      Real.mul_rpow (show (0 : ℝ) ≤ 4 ^ 3 by norm_num) (by norm_num),
      ← Real.rpow_natCast_mul (show (0 : ℝ) ≤ 4 by norm_num),
      show ((3 : ℕ) : ℝ) * (1 - 1 / 3 : ℝ) = ((2 : ℕ) : ℝ) by norm_num,
      Real.rpow_natCast]
    norm_num
  have h : 0 < ((1 : ℝ) + -63 / 80) ^ (1 - 1 / 3 : ℝ) := Real.rpow_pos_of_pos (by norm_num) _
  rw [hpow, ← neg_div, div_eq_div_iff (mul_pos (show (0 : ℝ) < 16 by norm_num) h).ne' h.ne']
  ring

-- At the excluded endpoint a = 1/2, an opposite pair gives equality.
example : (1 : ℝ) / (1 + 1 : ℝ) ^ (1 - 1 / 2 : ℝ) =
      -((-1 / 2 : ℝ) / (1 + -1 / 2 : ℝ) ^ (1 - 1 / 2 : ℝ)) ∧
    value (1 / 2) 1 = value (1 / 2) (-1 / 2) := by
  have hpow : ((1 : ℝ) + 1) ^ (1 / 2 : ℝ) = 2 * ((1 : ℝ) + -1 / 2) ^ (1 / 2 : ℝ) := by
    rw [show (1 : ℝ) + 1 = 2 ^ 2 * (1 + -1 / 2) by norm_num,
      Real.mul_rpow (show (0 : ℝ) ≤ 2 ^ 2 by norm_num) (by norm_num),
      ← Real.rpow_natCast_mul (show (0 : ℝ) ≤ 2 by norm_num),
      show ((2 : ℕ) : ℝ) * (1 / 2 : ℝ) = 1 by norm_num, Real.rpow_one]
  constructor
  · have h : 0 < ((1 : ℝ) + -1 / 2) ^ (1 / 2 : ℝ) := Real.rpow_pos_of_pos (by norm_num) _
    rw [show (1 : ℝ) - 1 / 2 = 1 / 2 by norm_num, hpow, ← neg_div,
      div_eq_div_iff (mul_pos (show (0 : ℝ) < 2 by norm_num) h).ne' h.ne']
    ring
  · unfold value
    rw [hpow]
    ring

-- With n = k = 1 the exponent ratio is 1/4.
example :
    (∫ θ : ℝ in (0 : ℝ)..2 * Real.pi, density (1 / 4) (4 * Real.sin θ)) <
      ∫ θ : ℝ in (0 : ℝ)..2 * Real.pi, density (1 / 4) (2 * Real.sin θ) := by
  simpa using turnTime_lt (a := 1 / 4) (by norm_num) (by norm_num) (k := 1)
    one_pos (A := 2) (B := 4) (by norm_num) (by norm_num)

example {z w : ℂ} {S T : ℝ} (hz : z ∈ periodAnnulus 1 1) (hw : w ∈ periodAnnulus 1 1)
    (hin : z ∈ connectedComponentIn (orbit 1 1 w)ᶜ 0)
    (hs : HasPeriod 1 1 z S) (ht : HasPeriod 1 1 w T) : T < S :=
  periodFunctionDecreasing_holds 1 1 one_pos one_pos z w S T hz hw hin hs ht

end EquivariantCenterPeriodTest
