/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Analysis.JohnDomain
import Mathlib.Analysis.Normed.Module.Basic

open MathlibExt.Analysis.JohnDomain
open MathlibExt.Analysis.SobolevMorreyWanted.Analysis.SobolevMorreyProblem (E)

namespace MathlibExtTest.Analysis.JohnDomain

-- The empty set has no center, so it is not a John domain.
example : ¬ IsBoundedJohnDomain (∅ : Set (E 2)) := by
  rintro ⟨-, -, x₀, hx₀, -⟩
  exact hx₀

-- In `ℝ⁰`, a single point, the whole space is a John domain: its boundary is empty, and all
-- displacements are `0`.
example : IsBoundedJohnDomain (Set.univ : Set (E 0)) := by
  refine ⟨isOpen_univ, Bornology.IsBounded.all _, 0, Set.mem_univ _, 1, le_rfl, fun x _ => ?_⟩
  refine ⟨(Path.refl x).cast rfl (Subsingleton.elim _ _), fun _ => Set.mem_univ _, fun t => ?_⟩
  simp [Subsingleton.elim ((Path.refl x).cast rfl (Subsingleton.elim (0 : E 0) x) t) x]

-- An open ball in the plane is a John domain with constant `1`: straight segments to the center
-- stay at least as far from the boundary sphere as they have moved.
example (x₀ : E 2) {r : ℝ} (hr : 0 < r) : IsBoundedJohnDomain (Metric.ball x₀ r) := by
  refine ⟨Metric.isOpen_ball, Metric.isBounded_ball, x₀, Metric.mem_ball_self hr, 1, le_rfl,
    fun x hx => ?_⟩
  let γ : Path x x₀ :=
    { toFun := fun t => x + (t : ℝ) • (x₀ - x)
      continuous_toFun := by fun_prop
      source' := by simp
      target' := by simp }
  have hd : dist x x₀ < r := hx
  have hγ0 : ∀ t : unitInterval, dist (γ t) x₀ = (1 - (t : ℝ)) * dist x x₀ := fun t => by
    have h1 : γ t - x₀ = (1 - (t : ℝ)) • (x - x₀) := by
      change x + (t : ℝ) • (x₀ - x) - x₀ = _
      rw [sub_smul, one_smul, smul_sub, smul_sub]
      abel
    rw [dist_eq_norm, h1, norm_smul, Real.norm_of_nonneg (by linarith [t.2.2]), ← dist_eq_norm]
  have hγx : ∀ t : unitInterval, dist (γ t) x = (t : ℝ) * dist x x₀ := fun t => by
    have h1 : γ t - x = (t : ℝ) • (x₀ - x) := by
      change x + (t : ℝ) • (x₀ - x) - x = _
      abel
    rw [dist_eq_norm, h1, norm_smul, Real.norm_of_nonneg t.2.1, ← dist_eq_norm, dist_comm]
  refine ⟨γ, fun t => ?_, fun t => ?_⟩
  · change dist (γ t) x₀ < r
    rw [hγ0]
    nlinarith [t.2.1, t.2.2, dist_nonneg (x := x) (y := x₀)]
  · rw [inv_one, one_mul, frontier_ball x₀ hr.ne', hγx]
    rw [Metric.le_infDist (NormedSpace.sphere_nonempty.mpr hr.le)]
    intro z hz
    have hz' : dist z x₀ = r := hz
    have htri := dist_triangle z (γ t) x₀
    rw [hγ0, hz', dist_comm z] at htri
    nlinarith [t.2.1, t.2.2, dist_nonneg (x := x) (y := x₀)]

end MathlibExtTest.Analysis.JohnDomain
