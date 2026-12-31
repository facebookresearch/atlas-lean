/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Analysis.Distribution.SokhotskiPlemelj

/-! Check the complete theorem through the proved library. -/

open Filter MeasureTheory Set
open scoped FourierTransform Real Topology
open MathlibExt.Analysis.Distribution.PlemeljLimitTemperedDistributionWanted
open MathlibExt.Analysis.Distribution.SokhotskiPlemeljWanted

example :
    ∃ pv : TemperedDistribution ℝ ℂ,
      (∀ φ : SchwartzMap ℝ ℂ,
        pv φ = principalValuePairing φ ∧
        Tendsto (fun ε : ℝ => ∫ x in {x : ℝ | ε ≤ |x|}, φ x / (x : ℂ))
          (nhdsWithin 0 (Ioi 0)) (nhds (pv φ)) ∧
        Tendsto (fun ε : ℝ => uPlusEps ε φ)
          (nhdsWithin 0 (Ioi 0)) (nhds (uPlus φ)) ∧
        Tendsto (fun ε : ℝ => uMinusEps ε φ)
          (nhdsWithin 0 (Ioi 0)) (nhds (uMinus φ))) ∧
      uPlus = pv - ((π : ℂ) * Complex.I) • TemperedDistribution.delta (0 : ℝ) ∧
      uMinus = pv + ((π : ℂ) * Complex.I) • TemperedDistribution.delta (0 : ℝ) ∧
      uPlus - uMinus = (-(2 * (π : ℂ) * Complex.I)) •
        TemperedDistribution.delta (0 : ℝ) ∧
      (∀ ψ : SchwartzMap ℝ ℂ,
        (𝓕 uPlus) ψ = -(2 * (π : ℂ) * Complex.I) * (∫ w in Ioi (0 : ℝ), ψ w)) ∧
      (∀ ψ : SchwartzMap ℝ ℂ,
        (𝓕 uMinus) ψ = (2 * (π : ℂ) * Complex.I) * (∫ w in Iio (0 : ℝ), ψ w)) ∧
      Distribution.dsupport (fun φ : SchwartzMap ℝ ℂ => (𝓕 uPlus) φ) = Ici (0 : ℝ) ∧
      Distribution.dsupport (fun φ : SchwartzMap ℝ ℂ => (𝓕 uMinus) φ) = Iic (0 : ℝ) ∧
      (∀ ψ : SchwartzMap ℝ ℂ,
        (𝓕 pv) ψ = -((π : ℂ) * Complex.I) *
          (∫ w : ℝ, (Real.sign w : ℂ) * ψ w)) ∧
      (∀ ε : ℝ, 0 < ε →
        ∃ uPlusε uMinusε : TemperedDistribution ℝ ℂ,
          (∀ φ : SchwartzMap ℝ ℂ, uPlusε φ = uPlusEps ε φ) ∧
          (∀ φ : SchwartzMap ℝ ℂ, uMinusε φ = uMinusEps ε φ) ∧
          (∀ ψ : SchwartzMap ℝ ℂ,
            (𝓕 uPlusε) ψ = -(2 * (π : ℂ) * Complex.I) *
              (∫ w in Ioi (0 : ℝ), (Real.exp (-2 * π * ε * w) : ℂ) * ψ w)) ∧
          (∀ ψ : SchwartzMap ℝ ℂ,
            (𝓕 uMinusε) ψ = (2 * (π : ℂ) * Complex.I) *
              (∫ w in Iio (0 : ℝ), (Real.exp (2 * π * ε * w) : ℂ) * ψ w))) :=
  sokhotskiPlemelj_and_fourier
