/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Probability.BranchingProcess.GaltonWatsonMartingale
import Mathlib.Analysis.Real.Sqrt

/-!
# Tests for Galton–Watson generating-function martingales

The power $0^{Z_{n+1}}$ indicates extinction by that generation. With two children per individual,
successive square roots give a backward sequence for the generating function `s ↦ s²`.
-/

open MeasureTheory ProbabilityTheory MathlibExt.Probability MathlibExt.Probability.GaltonWatson

namespace MathlibExtTest.Probability.BranchingProcess.GaltonWatsonMartingale

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {L : ℕ × ℕ → Ω → ℕ}
    (hL : ∀ j, Measurable (L j)) (hindep : iIndepFun L μ) {Z : ℕ → Ω → ℕ}
    (hzero : ∀ ω, Z 0 ω = 1)
    (hsucc : ∀ n ω, Z (n + 1) ω = ∑ i ∈ Finset.range (Z n ω), L (n, i) ω)

include hL hindep hzero hsucc

-- An empty generation stays empty, even when the offspring law gives zero mass to zero.
example {ν : Measure ℕ} (hlaw : ∀ j, μ.map (L j) = ν) :
    ∃ hZ : (∀ n, StronglyMeasurable (Z n)),
      let 𝒢 := Filtration.natural (β := fun _ : ℕ => ℕ) Z hZ
      ∀ n, μ[(Z (n + 1) ⁻¹' {0}).indicator (1 : Ω → ℝ) | 𝒢 n] =ᵐ[μ]
        fun ω => if Z n ω = 0 then 1 else ν.real {0} ^ Z n ω := by
  obtain ⟨hZ, hstep, _⟩ := condExp_pow_and_martingale hL hindep hlaw hzero hsucc
  refine ⟨hZ, ?_⟩
  intro 𝒢 n
  have h := hstep n 0 ⟨le_rfl, zero_le_one⟩
  have hfun : (fun ω => (0 : ℝ) ^ Z (n + 1) ω) =
      (Z (n + 1) ⁻¹' {0}).indicator (1 : Ω → ℝ) := by
    funext ω
    by_cases he : Z (n + 1) ω = 0 <;> simp [he, Set.indicator]
  rw [hfun, pgf_zero id ν measurable_id] at h
  filter_upwards [h] with ω hω
  rw [hω]
  change ν.real {0} ^ Z n ω = _
  by_cases he : Z n ω = 0 <;> simp [he]

-- Interior starting values give nonconstant sequences. Both endpoints are also allowed.
example (hlaw : ∀ j, μ.map (L j) = Measure.dirac 2) (x : ℝ) (hx : x ∈ Set.Icc 0 1) :
    ∃ hZ : (∀ n, StronglyMeasurable (Z n)),
      let 𝒢 := Filtration.natural (β := fun _ : ℕ => ℕ) Z hZ
      Martingale (fun n ω => (Real.sqrt^[n] x) ^ Z n ω) 𝒢 μ ∧
        ∀ n ω, (Real.sqrt^[n] x) ^ Z n ω ∈ Set.Icc 0 1 := by
  obtain ⟨hZ, _, hmart⟩ := condExp_pow_and_martingale hL hindep hlaw hzero hsucc
  have hs (n : ℕ) : Real.sqrt^[n] x ∈ Set.Icc 0 1 := by
    induction n with
    | zero => exact hx
    | succ n ih =>
      rw [Function.iterate_succ_apply']
      exact ⟨Real.sqrt_nonneg _, Real.sqrt_le_one.mpr ih.2⟩
  have hrec (n : ℕ) : pgf id (Measure.dirac 2) (Real.sqrt^[n + 1] x) = Real.sqrt^[n] x := by
    rw [Function.iterate_succ_apply']
    simpa [pgf] using Real.sq_sqrt (hs n).1
  exact ⟨hZ, hmart (fun n => Real.sqrt^[n] x) hs hrec⟩

end MathlibExtTest.Probability.BranchingProcess.GaltonWatsonMartingale
