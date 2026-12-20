/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Geometry.Manifold.MFDeriv.FDeriv
public import MathlibExt.Geometry.Manifold.RiemannSurface.MapIdentity

/-!
# Tests for the identity theorem for holomorphic maps between one-dimensional complex manifolds
-/

@[expose] public section

open Set Filter Topology
open scoped Manifold ContDiff

namespace MathlibExtTest.Geometry.Manifold.RiemannSurface.MapIdentity

open _root_.RiemannSurface

-- The statement for analytic manifolds.
example {Z W : Type*} [TopologicalSpace Z] [ChartedSpace ℂ Z] [IsManifold 𝓘(ℂ) ω Z]
    [ConnectedSpace Z] [TopologicalSpace W] [ChartedSpace ℂ W] [IsManifold 𝓘(ℂ) ω W] [T2Space W]
    {f g : Z → W} (hf : MDifferentiable 𝓘(ℂ) 𝓘(ℂ) f) (hg : MDifferentiable 𝓘(ℂ) 𝓘(ℂ) g) {p : Z}
    (h : ∃ᶠ x in 𝓝[≠] p, f x = g x) : f = g :=
  eq_of_frequently_eq hf hg h

-- An entire function equal to `exp` on the unit disc is `exp`.
example (f : ℂ → ℂ) (hf : Differentiable ℂ f) (h : EqOn f Complex.exp (Metric.ball 0 1)) :
    f = Complex.exp :=
  eq_of_eqOn_of_isOpen hf.mdifferentiable Complex.differentiable_exp.mdifferentiable
    Metric.isOpen_ball ⟨0, by simp⟩ h

-- Two entire functions agreeing at the points `1 / (n + 1)` are equal.
example (f g : ℂ → ℂ) (hf : Differentiable ℂ f) (hg : Differentiable ℂ g)
    (h : ∀ n : ℕ, f (1 / (n + 1)) = g (1 / (n + 1))) : f = g := by
  refine eq_of_frequently_eq hf.mdifferentiable hg.mdifferentiable (p := 0) ?_
  have ht : Tendsto (fun n : ℕ ↦ (1 / ((n : ℂ) + 1))) atTop (𝓝[≠] 0) := by
    refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_
      (Eventually.of_forall fun n ↦ by simp [Nat.cast_add_one_ne_zero])
    simpa using (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℂ))
  exact ht.frequently (Frequently.of_forall h)

end MathlibExtTest.Geometry.Manifold.RiemannSurface.MapIdentity
