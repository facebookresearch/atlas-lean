/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.Analysis.FunctionalAnalysis.CircleKernelAscoli
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

open MeasureTheory Filter Topology Metric Set Complex ContinuousMap Real
open scoped NNReal

-- With a point mass, the integrals reduce to scalar multiples of a single kernel slice.
example {X : Type*} [MetricSpace X] [CompactSpace X] (K : C(X × Unit, ℂ))
    (a : ℕ → ℂ) (h : ∀ n, ‖a n‖ ≤ 1) :
    ∃ (g : C(X, ℂ)) (φ : ℕ → ℕ), StrictMono φ ∧
      TendstoUniformly (fun n x => a (φ n) * K (x, ())) g atTop := by
  obtain ⟨g, φ, hm, hu⟩ := exists_uniform_subsequence_kernel_integrals
    (μ := Measure.dirac ()) (γ := id) measurable_id K (fun n _ => a n) (fun n => integrable_const _)
    (M := 1) (fun n => by simpa using h n)
  exact ⟨g, φ, hm, by simpa only [integral_dirac, id_eq] using hu⟩

private noncomputable def turn : C(ℝ, sphere (0 : ℂ) 1) :=
  ⟨fun t => ⟨Complex.exp (((2 * π * t : ℝ) : ℂ) * I),
    mem_sphere_zero_iff_norm.mpr (norm_exp_ofReal_mul_I _)⟩, by fun_prop⟩

-- Test an actual circle traversal, not just an abstract integrable speed assumption.
example (K : C(closedBall (0 : ℂ) 1 × sphere (0 : ℂ) 1, ℂ)) (f : ℕ → C(sphere (0 : ℂ) 1, ℂ))
    (h : ∀ n w, ‖f n w‖ ≤ 1) :
    ∃ (g : C(closedBall (0 : ℂ) 1, ℂ)) (φ : ℕ → ℕ), StrictMono φ ∧ TendstoUniformly
      (fun n z => ∫ t in (0 : ℝ)..1, (‖deriv (fun r => (turn r : ℂ)) t‖ : ℂ) *
        f (φ n) (turn t) * K (z, turn t)) g atTop := by
  have hc : ContDiff ℝ 1 (fun r => (turn r : ℂ)) := by
    change ContDiff ℝ 1 (fun r : ℝ => Complex.exp (((2 * π * r : ℝ) : ℂ) * I))
    exact Complex.contDiff_exp.comp
      ((Complex.ofRealCLM.contDiff.comp (contDiff_const.mul contDiff_id)).mul contDiff_const)
  exact exists_uniform_subsequence_circle_arc_kernel turn
    ((contDiff_one_iff_deriv.mp hc).2.norm.intervalIntegrable _ _) K f (B := 1) h
