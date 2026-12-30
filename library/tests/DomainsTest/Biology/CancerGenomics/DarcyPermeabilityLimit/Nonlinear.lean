/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Biology.CancerGenomics.DarcyPermeabilityLimit.Nonlinear

open Domains.Biology.CancerGenomics.DarcyPermeabilityLimit
open MathlibExt.Analysis.SobolevMorreyWanted.Analysis.SobolevMorreyProblem (E)
open MeasureTheory Filter Set Topology
open scoped ENNReal

-- A varying factor converging to zero in square mean kills a weakly convergent flux.
example {μ : Measure ℝ} {ν : Measure (E 3)} {u : ℝ → E 3 → ℝ}
    {w v : ℕ → ℝ → E 3 → ℝ} (h : FieldLimit μ ν w u)
    {C : ℝ≥0∞} (hC : C ≠ ⊤) (hb : ∀ n, eLpNorm (Function.uncurry (w n)) 2 (μ.prod ν) ≤ C)
    (hu : MemLp (Function.uncurry u) 2 (μ.prod ν))
    (hv : ∀ n, MemLp (Function.uncurry (v n)) 2 (μ.prod ν))
    (ht : Tendsto (fun n => eLpNorm (Function.uncurry (v n)) 2 (μ.prod ν)) atTop (𝓝 0)) :
    FieldLimit μ ν (fun n => w n * v n) 0 := by
  have he : Function.uncurry (0 : ℝ → E 3 → ℝ) = 0 := rfl
  simpa using h.mul_strong (z := 0) hC hb hu hv (by rw [he]; exact MemLp.zero)
    (by rw [he]; exact measurable_zero) (by simpa only [he, sub_zero] using ht)
