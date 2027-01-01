/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.AlgebraicGeometry.HorizontalRadialEquation

open MathlibExt.AlgebraicGeometry.HorizontalRadial
open scoped unitInterval

example (a : C(I, ℝ →L[ℝ] ℝ)) (p : C(I, ℝ)) (t : I) :
    act a p t = a t (p t) := rfl

example (A : ℝ → ℝ →L[ℝ] (Fin 0 → ℂ) →L[ℝ] (Fin 0 → ℂ)) (p : C(I, Fin 0 → ℂ)) :
    system A 0 p = p := by rw [system_zero]; rfl

open Filter Topology
open scoped ContDiff

example (A : ℝ → ℝ →L[ℝ] ℝ →L[ℝ] ℝ) (h : ContDiff ℝ ∞ A) (u : ℝ) :
    ∀ᶠ v in 𝓝 (0 : ℝ), system A v (solution A u v) = ContinuousMap.const I u ∧
      DifferentiableAt ℝ (solution A u) v :=
  (solution_variation (fun _ _ => h.contDiffAt) zero_lt_one u).mono
    fun _ hv => ⟨hv.1, hv.2.1⟩
