/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Probability.ConvergenceOfTypes
import Mathlib.Probability.Distributions.Uniform

open MeasureTheory ProbabilityTheory Filter
open scoped Topology ENNReal
open MathlibExt.Probability.StableDistribution

-- The limiting normal laws determine both constants, not just a subsequential pair.
example {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {X : ℕ → Ω → ℝ} {a b : ℕ → ℝ} (ha : ∀ n, 0 < a n)
    (hx : TendstoInDistribution X atTop id (fun _ ↦ μ) (gaussianReal 0 1))
    (hy : TendstoInDistribution (fun n ω ↦ a n * X n ω + b n) atTop id
      (fun _ ↦ μ) (gaussianReal 3 4)) : Tendsto a atTop (𝓝 2) ∧ Tendsto b atTop (𝓝 3) := by
  obtain ⟨A, B, hpos, hA, hB, h⟩ := convergence_of_types ha hx hy
    (by simpa using isNondegenerate_gaussianReal (μ := 0) (v := 1) (by norm_num))
    (by simpa using isNondegenerate_gaussianReal (μ := 3) (v := 4) (by norm_num))
  change (gaussianReal 3 4).map id = (gaussianReal 0 1).map ((· + B) ∘ (A * ·)) at h
  rw [Measure.map_id, ← Measure.map_map (by fun_prop) (by fun_prop), gaussianReal_map_const_mul,
    gaussianReal_map_add_const, gaussianReal_ext_iff] at h
  obtain ⟨hmean, hvar⟩ := h
  have hsq := congrArg NNReal.toReal hvar
  norm_num at hmean hsq
  have heq : A = 2 := by nlinarith
  simpa only [heq, ← hmean] using And.intro hA hB

-- Discontinuous limiting distribution functions are allowed: a law with two atoms suffices.
private noncomputable abbrev twoPoint := Measure.uniformOfFinset ({0, 1} : Finset ℝ)

private instance : IsProbabilityMeasure twoPoint := ⟨by
  rw [twoPoint, Measure.uniformOfFinset_apply]
  norm_num
  exact ENNReal.div_self (by norm_num) (by finiteness)⟩

private lemma twoPoint_nondegenerate : IsNondegenerate twoPoint := by
  rintro ⟨c, hc⟩
  have h (x : ℝ) (hx : x ∈ ({0, 1} : Finset ℝ)) : x = c := by
    by_contra hne
    have hmass := congrArg (fun m : Measure ℝ ↦ m {x}) hc
    change Measure.uniformOfFinset ({0, 1} : Finset ℝ) {x} = Measure.dirac c {x} at hmass
    rw [Measure.uniformOfFinset_apply_singleton_of_mem hx] at hmass
    have hcx : c ≠ x := Ne.symm hne
    simp [Measure.dirac_apply', hcx] at hmass
  have h₀ := h 0 (by simp)
  have h₁ := h 1 (by simp)
  linarith

example {a b : ℕ → ℝ} (ha : ∀ n, 0 < a n)
    (hy : TendstoInDistribution (fun n (x : ℝ) ↦ a n * x + b n) atTop id
      (fun _ ↦ twoPoint) twoPoint) : ∃ A : ℝ, 0 < A ∧ Tendsto a atTop (𝓝 A) := by
  have hx := tendstoInDistribution_const (μ' := twoPoint) (l := atTop (α := ℕ)) aemeasurable_id
  obtain ⟨A, _, hpos, hA, _⟩ := convergence_of_types ha hx hy
    (by simpa using twoPoint_nondegenerate) (by simpa using twoPoint_nondegenerate)
  exact ⟨A, hpos, hA⟩
