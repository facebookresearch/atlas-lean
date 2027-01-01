/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

import MathlibExt.Dynamics.BourgainErgodic

open MathlibExt.Dynamics.BourgainErgodicWanted.Dynamics.BourgainErgodic
open Filter MeasureTheory
open scoped ENNReal Topology

example {X : Type*} (T : X → X) (f : X → ℝ) (x : X) :
    polynomialErgodicAverage (fun _ => 3) T f 1 x = f (T^[3] x) := by
  simp [polynomialErgodicAverage]

example {X : Type*} [MeasurableSpace X] {μ : Measure X} [IsProbabilityMeasure μ]
    {p : ℝ≥0∞} (hp : 1 < p) (hpt : p ≠ ∞) {T : X → X} (hT : MeasurePreserving T μ μ)
    {f : X → ℝ} (hf : MemLp f p μ) :
    ∃ F : X → ℝ, ∀ᵐ x ∂μ, Tendsto (fun n : ℕ =>
      polynomialErgodicAverage (fun i => i ^ 2) T f (n + 1) x) atTop (𝓝 (F x)) := by
  apply bourgain_polynomial_ergodic hp hpt hT _ hf
  refine ⟨Polynomial.X ^ 2, fun n => ?_⟩
  simp
  rw [← Nat.cast_pow, Int.toNat_natCast]
