/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Calculus.ContDiff.RCLike
import MathlibExt.Analysis.ODE.MaximalSolution

/-!
# Complete trajectories for compactly supported vector fields

A continuously differentiable field with compact support is globally Lipschitz, so the global
existence theorem for Lipschitz ODEs applies to the autonomous equation `z′ = f(z)`.
-/

@[expose] public section

namespace ODE

/-- In a complete real normed space, for any continuously differentiable compactly supported
vector field `f` and any initial point `x`, a trajectory through `x` at zero solves `z′ = f(z)`
at every real time.
Sources: J. M. Lee, *Introduction to Smooth Manifolds*, 2nd ed., Theorem 9.16;
Banach-space version derived here from global existence for Lipschitz vector fields. -/
theorem exists_global_of_compactSupport {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] {f : E → E} (hd : ContDiff ℝ 1 f) (hc : HasCompactSupport f) (x : E) :
    ∃ z : ℝ → E, z 0 = x ∧ ∀ t, HasDerivAt z (f (z t)) t := by
  obtain ⟨L, hL⟩ := ContDiff.lipschitzWith_of_hasCompactSupport hc hd one_ne_zero
  exact (MathlibExt.Analysis.ODE.MaximalSolutionWanted.ode_global_exists_of_global_lipschitz
    (fun _ ↦ f) 0 x L (hd.continuous.comp continuous_snd) (fun _ ↦ hL)).exists

end ODE
