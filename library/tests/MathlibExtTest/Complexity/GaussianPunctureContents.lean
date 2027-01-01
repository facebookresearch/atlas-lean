/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Complexity.GaussianPunctureContents
import Mathlib.Tactic.NormNum

open MathlibExt.Complexity Finset MeasureTheory ProbabilityTheory Set Metric Filter
open scoped BigOperators Topology

/-! The four conclusions at the nonzero puncture `1`, with their expected types written out, so
that the density appears as `g(1)` rather than `g(0)`. -/

/-- Frontier tube of the singleton `{1}`, divided by `2r`. -/
example :
    Tendsto (fun r => (gaussianReal 0 1).real (thickening r (frontier ({1} : Set ℝ))) / (2 * r))
    (𝓝[>] 0) (𝓝 (gaussianPDFReal 0 1 1)) :=
  (gaussian_puncture_contents 1 true).1

/-- Frontier tube of the complement of `{1}`, divided by `2r`. -/
example :
    Tendsto (fun r => (gaussianReal 0 1).real (thickening r (frontier ({1}ᶜ : Set ℝ))) / (2 * r))
    (𝓝[>] 0) (𝓝 (gaussianPDFReal 0 1 1)) :=
  (gaussian_puncture_contents 1 false).1

/-- Enlargement increment of the singleton `{1}`, divided by `r`: twice the density at `1`. -/
example : Tendsto (fun r => ((gaussianReal 0 1).real (thickening r ({1} : Set ℝ)) -
      (gaussianReal 0 1).real ({1} : Set ℝ)) / r)
    (𝓝[>] 0) (𝓝 (2 * gaussianPDFReal 0 1 1)) :=
  (gaussian_puncture_contents 1 true).2.1

/-- Enlargement increment of the complement of `{1}`, divided by `r`: zero. -/
example : Tendsto (fun r => ((gaussianReal 0 1).real (thickening r ({1}ᶜ : Set ℝ)) -
      (gaussianReal 0 1).real ({1}ᶜ : Set ℝ)) / r)
    (𝓝[>] 0) (𝓝 0) :=
  (gaussian_puncture_contents 1 false).2.1

/-- Local mass fractions on the ball of radius `1/2` around `1`. -/
example : (gaussianReal 0 1).real (ball 1 (1 / 2) ∩ ({1} : Set ℝ)) /
      (gaussianReal 0 1).real (ball 1 (1 / 2)) = 0 :=
  (gaussian_puncture_contents 1 true).2.2.1 1 (1 / 2) (by norm_num)

example : (gaussianReal 0 1).real (ball 1 (1 / 2) ∩ ({1}ᶜ : Set ℝ)) /
      (gaussianReal 0 1).real (ball 1 (1 / 2)) = 1 :=
  (gaussian_puncture_contents 1 false).2.2.1 1 (1 / 2) (by norm_num)

/-- No disagreement about membership in `{1}` under any coupling with standard Gaussian
marginals. -/
example (γ : Measure (ℝ × ℝ)) (h₁ : γ.map Prod.fst = gaussianReal 0 1)
    (h₂ : γ.map Prod.snd = gaussianReal 0 1) :
    γ {z | (z.1 ∈ ({1} : Set ℝ)) ≠ (z.2 ∈ ({1} : Set ℝ))} = 0 :=
  (gaussian_puncture_contents 1 true).2.2.2 γ h₁ h₂

example (γ : Measure (ℝ × ℝ)) (h₁ : γ.map Prod.fst = gaussianReal 0 1)
    (h₂ : γ.map Prod.snd = gaussianReal 0 1) :
    γ {z | (z.1 ∈ ({1}ᶜ : Set ℝ)) ≠ (z.2 ∈ ({1}ᶜ : Set ℝ))} = 0 :=
  (gaussian_puncture_contents 1 false).2.2.2 γ h₁ h₂
