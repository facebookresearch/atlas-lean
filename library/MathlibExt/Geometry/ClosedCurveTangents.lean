/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Geometry.FaryMilnorShared
public import Mathlib.Algebra.Ring.Periodic
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Normed.Module.Normalize
import Mathlib.Analysis.Calculus.LocalExtr.Rolle
import Mathlib.Analysis.InnerProductSpace.Calculus

/-!
# Tangent directions along a closed space curve

Project the curve onto a fixed axis. The height returns to its initial value after a
period, so Rolle's theorem gives a velocity perpendicular to the axis inside that period.
-/

open MathlibExt.Geometry.FaryMilnorWanted.Geometry.FaryMilnorProblem
open Set
open scoped ContDiff RealInnerProductSpace

namespace SpaceCurve

private theorem exists_orthogonal_velocity {γ : ℝ → Space} {L : ℝ}
    (hL : 0 < L) (hclose : γ 0 = γ L) (hγ : Differentiable ℝ γ) (e : Space) :
    ∃ t ∈ Ioo 0 L, ⟪velocity γ t, e⟫ = 0 := by
  have hd (t : ℝ) : HasDerivAt (fun s => ⟪γ s, e⟫) ⟪velocity γ t, e⟫ t := by
    have hv : HasDerivAt γ (velocity γ t) t := (hγ t).hasDerivAt
    simpa only [inner_zero_right, zero_add] using hv.inner ℝ (hasDerivAt_const t e)
  exact exists_hasDerivAt_eq_zero (f := fun t => ⟪γ t, e⟫)
    (f' := fun t => ⟪velocity γ t, e⟫) hL
    (fun t _ => (hd t).continuousAt.continuousWithinAt)
    (congrArg (fun x : Space => ⟪x, e⟫) hclose) (fun t _ => hd t)

/-- **The tangents of a closed space curve escape every open hemisphere.** Let `γ` be a
smooth curve in Euclidean three-space with a positive period `L` and nowhere zero velocity.
For each unit vector `e`, some `t` strictly between zero and `L` has a forward unit tangent
whose component along `e` is nonpositive. The curve may cross itself and its speed may vary.

Source: [A. Petrunin and S. Zamora Barrera, *What is differential geometry? Curves and
surfaces* (§3E, proof of Theorem 3.11, pp. 31–32, third printing)][petrunin2025curves].
The authors use a unit-speed traversal and a vertical axis. Here we normalize the velocity
in the given periodic parameter and allow any axis. -/
public theorem tangents_not_in_open_hemisphere {γ : ℝ → Space} {L : ℝ}
    (hL : 0 < L) (hperiod : Function.Periodic γ L) (hγ : ContDiff ℝ ∞ γ)
    (hreg : ∀ t, velocity γ t ≠ 0) (e : Metric.sphere (0 : Space) 1) :
    ∃ t ∈ Ioo 0 L, ‖NormedSpace.normalize (velocity γ t)‖ = 1 ∧
      ⟪NormedSpace.normalize (velocity γ t), e.val⟫ ≤ 0 := by
  obtain ⟨t, ht, hperp⟩ := exists_orthogonal_velocity (γ := γ) hL hperiod.eq.symm
    (hγ.differentiable (by simp)) e.val
  refine ⟨t, ht, NormedSpace.norm_normalize (hreg t), ?_⟩
  apply le_of_eq
  rw [NormedSpace.normalize, real_inner_smul_left, hperp, mul_zero]

end SpaceCurve
