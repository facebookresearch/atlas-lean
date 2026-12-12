/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Biology.PopulationGenetics.SplittingTreeFrequencySpectrum
import DomainsTest.Biology.PopulationGenetics.SplittingTree

/-!
# Tests for the allelic frequency spectrum of a splitting tree

The Yule tree: individuals never die (`PV = δ_∞`) and give birth at rate `b > 0`. The hypotheses
of the statements are satisfiable for it:

* the lifespan measure `Λ = b δ_∞` has the Laplace exponent `ψ(x) = x - b`
  (`laplaceExponent_dirac_top`), whose largest nonnegative root is `α = b > 0`;
* `W(t) = e^{b t}` is the scale function of `Λ` (`isScaleFunction_dirac_top`);
* `PV {0} = 0`.

The constant `c_k` is nonnegative when the clonal scale function is at least `1`, in particular
for the Yule tree with a mutation rate `θ < b`.
-/

open MeasureTheory Set
open scoped ENNReal
open Domains.Biology.PopulationGenetics.SplittingTree
open Domains.Biology.PopulationGenetics.SplittingTreeFrequencySpectrum
open DomainsTest.Biology.PopulationGenetics.SplittingTree

namespace DomainsTest.Biology.PopulationGenetics.SplittingTreeFrequencySpectrum

/-- The lifetime law `δ_∞` has no mass at `0`. -/
example : (Measure.dirac (⊤ : ℝ≥0∞)) {0} = 0 := by simp

/-- The largest nonnegative root of `ψ` is `α = b`. -/
example {b : ℝ} (hb : 0 < b) :
    IsGreatest {x | 0 ≤ x ∧ laplaceExponent (ENNReal.ofReal b • Measure.dirac (⊤ : ℝ≥0∞)) x = 0}
      b := by
  refine ⟨⟨hb.le, by simp [laplaceExponent_dirac_top hb.le]⟩, fun y hy => ?_⟩
  have := hy.2
  rw [laplaceExponent_dirac_top hb.le] at this
  linarith

/-- `W(t) = e^{b t}` is the scale function of the Yule lifespan measure. -/
example {b : ℝ} (hb : 0 < b) :
    IsScaleFunction (ENNReal.ofReal b • Measure.dirac (⊤ : ℝ≥0∞)) fun t => Real.exp (b * t) :=
  isScaleFunction_dirac_top hb.le

/-- The constant `c_k` is nonnegative when the clonal scale function is at least `1`. -/
theorem spectrumConstant_nonneg {W : ℝ → ℝ} {θ : ℝ} (hθ : 0 ≤ θ)
    (hW : ∀ a, 0 < a → 1 ≤ clonalScale W θ a) (k : ℕ) : 0 ≤ spectrumConstant W θ k := by
  refine setIntegral_nonneg measurableSet_Ioi fun a ha => ?_
  have h1 := hW a ha
  have hpos : 0 < clonalScale W θ a := by linarith
  have hsub : 0 ≤ 1 - 1 / clonalScale W θ a := by
    rw [sub_nonneg, div_le_one hpos]
    exact h1
  positivity

/-- For the Yule tree with a mutation rate `0 < θ < b`, `c_k ≥ 0`. -/
example {b θ : ℝ} (hθ : 0 < θ) (hb : θ < b) (k : ℕ) :
    0 ≤ spectrumConstant (fun t => Real.exp (b * t)) θ k := by
  refine spectrumConstant_nonneg hθ.le (fun a ha => ?_) k
  rw [clonalScale_exp hb.ne', le_div_iff₀ (sub_pos.2 hb)]
  have h1 : 1 ≤ Real.exp ((b - θ) * a) := Real.one_le_exp (mul_nonneg (sub_pos.2 hb).le ha.le)
  nlinarith [h1, hθ, hb]

end DomainsTest.Biology.PopulationGenetics.SplittingTreeFrequencySpectrum
