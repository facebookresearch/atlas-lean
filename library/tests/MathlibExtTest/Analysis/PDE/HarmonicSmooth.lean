/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.Analysis.PDE.HarmonicSmooth
import Mathlib.Analysis.InnerProductSpace.Harmonic.Constructions
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

open MeasureTheory Metric Set InnerProductSpace
open scoped ContDiff Laplacian

-- A locally integrable function with the ball mean value property on the open unit ball of
-- `ℝ²` is differentiable there.
example {u : EuclideanSpace ℝ (Fin 2) → ℝ} (hu : LocallyIntegrableOn u (ball 0 1) volume)
    (hmv : ∀ x r, 0 < r → closedBall x r ⊆ ball 0 1 → ⨍ y in closedBall x r, u y = u x) :
    DifferentiableOn ℝ u (ball 0 1) :=
  (HarmonicSmooth.contDiffOn_of_forall_average_closedBall isOpen_ball hu hmv).differentiableOn
    (by simp)

-- The real part of the complex exponential is smooth on the plane, as a harmonic function.
example : ContDiffOn ℝ ∞ (fun z : ℂ ↦ (Complex.exp z).re) univ :=
  HarmonicSmooth.contDiffOn_of_harmonicOnNhd isOpen_univ fun _ _ ↦
    (analyticAt_cexp (z := _)).harmonicAt_re

-- A `C²` function with vanishing Laplacian on an open subset of `ℝ³` is `C³` there.
example {Ω : Set (EuclideanSpace ℝ (Fin 3))} (hΩ : IsOpen Ω) {u : EuclideanSpace ℝ (Fin 3) → ℝ}
    (hu : ContDiffOn ℝ 2 u Ω) (hΔ : ∀ x ∈ Ω, Δ u x = 0) : ContDiffOn ℝ 3 u Ω :=
  (HarmonicSmooth.contDiffOn_of_laplacian_eq_zero hΩ hu hΔ).of_le (by norm_cast)
