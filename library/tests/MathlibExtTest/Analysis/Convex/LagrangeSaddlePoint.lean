/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Analysis.Convex.LagrangeSaddlePoint
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

namespace MathlibExt.Analysis.Convex.LagrangeDuality

private theorem lagrangian_unit (f₀ : ℝ → ℝ) (f : Unit → ℝ → ℝ) (x : ℝ) (η : Unit → ℝ) :
    lagrangian f₀ f x η = f₀ x + η () * f () x := by
  have h : Pi.single () (η ()) = η := by
    funext i
    cases i
    simp
  simpa only [h] using lagrangian_single f₀ f x () (η ())

-- On the nonconvex domain `{0, 1}`, minimize `2 + 2x` subject to `-x ≤ 0`.
private def domain : Set ℝ := {0, 1}
private def objective (x : ℝ) : ℝ := 2 + 2 * x
private def constraint (_ : Unit) (x : ℝ) : ℝ := -x

private theorem zero_mem_domain : (0 : ℝ) ∈ domain := by simp [domain]

private theorem lagrangian_at_zero (η : Unit → ℝ) : lagrangian objective constraint 0 η = 2 := by
  simp [lagrangian_unit, objective, constraint]

private theorem lagrangian_at_one (η : Unit → ℝ) : lagrangian objective constraint 1 η = 4 - η () := by
  rw [lagrangian_unit]
  dsimp [objective, constraint]
  ring

-- At `x = 0` all multipliers give `2`. With multiplier `1`, the other point has value `3`.
example : IsSaddlePointOn domain {η | 0 ≤ η} (lagrangian objective constraint) 0 (fun _ => 1) := by
  intro z hz η _
  rw [lagrangian_at_zero]
  rcases (show z = 0 ∨ z = 1 by simpa [domain] using hz) with rfl | rfl
  · rw [lagrangian_at_zero]
  · norm_num [lagrangian_at_one]

-- Compute `g(1)` directly, then sandwich both optimal values between it and `f₀(0)`.
private theorem optimal_values :
    dualFunction domain objective constraint (fun _ => 1) = ((2 : ℝ) : EReal) ∧
      dualValue domain objective constraint = ((2 : ℝ) : EReal) ∧
      primalValue domain objective constraint = ((2 : ℝ) : EReal) := by
  have hg : dualFunction domain objective constraint (fun _ => 1) = ((2 : ℝ) : EReal) := by
    refine le_antisymm ?_ (le_dualFunction_iff.2 ?_)
    · have h := (le_dualFunction_iff (D := domain) (f₀ := objective) (f := constraint)
          (μ := fun _ => 1)).1 le_rfl 0 zero_mem_domain
      simpa only [lagrangian_at_zero] using h
    · intro z hz
      apply EReal.coe_le_coe_iff.2
      rcases (show z = 0 ∨ z = 1 by simpa [domain] using hz) with rfl | rfl
      · rw [lagrangian_at_zero]
      · norm_num [lagrangian_at_one]
  have hgd : dualFunction domain objective constraint (fun _ => 1) ≤
      dualValue domain objective constraint := le_dualValue (fun _ => zero_le_one)
  rw [hg] at hgd
  have hdp := dualValue_le_primalValue domain objective constraint
  have hp : primalValue domain objective constraint ≤ ((2 : ℝ) : EReal) := by
    simpa [objective] using
      primalValue_le_of_feasible (f₀ := objective) (f := constraint) zero_mem_domain
        (fun _ => by simp [constraint])
  exact ⟨hg, le_antisymm (hdp.trans hp) hgd, le_antisymm hp (hgd.trans hdp)⟩

-- Multiplier `3` fails the primal minimization inequality: the values are `2` and `1`.
example : ¬ IsSaddlePointOn domain {η | 0 ≤ η} (lagrangian objective constraint) 0 (fun _ => 3) := by
  intro hs
  have h := hs 1 (by simp [domain]) (fun _ => 3) (fun _ => by norm_num)
  norm_num [lagrangian_at_zero, lagrangian_at_one] at h

-- If the constraint is constantly `1`, raising the multiplier by `1` at the sole point defeats
-- the dual maximization inequality for every nonnegative multiplier.
example (μ : Unit → ℝ) (hμ : 0 ≤ μ) :
    ¬ IsSaddlePointOn ({(1 : ℝ)} : Set ℝ) {η | 0 ≤ η}
      (lagrangian objective (fun _ _ => 1)) 1 μ := by
  intro hs
  have h := hs 1 (by simp) (fun _ => μ () + 1) (fun _ => by linarith [hμ ()])
  simp only [lagrangian_unit, mul_one] at h
  linarith

-- A client recovers the saddle inequalities from the independently computed optima.
example : IsSaddlePointOn domain {η | 0 ≤ η} (lagrangian objective constraint) 0 (fun _ => 1) := by
  obtain ⟨hg, hd, hp⟩ := optimal_values
  exact (lagrangian_saddle_iff_optimal_and_value_eq zero_mem_domain (fun _ => zero_le_one)).2
    ⟨fun _ => by simp [constraint], by simpa [objective] using hp,
      hg.trans hd.symm, hd.trans hp.symm⟩

end MathlibExt.Analysis.Convex.LagrangeDuality
