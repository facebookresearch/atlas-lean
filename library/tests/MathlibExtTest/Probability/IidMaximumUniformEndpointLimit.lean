/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Probability.IidMaximumUniformEndpointLimit
import Mathlib.MeasureTheory.Constructions.UnitInterval
import Mathlib.Probability.Independence.InfinitePi

/-! # Endpoint scaling on the countable product of unit intervals -/

open Filter MeasureTheory ProbabilityTheory MathlibExt.Probability.IidMaximumWanted
open scoped Topology unitInterval

-- At x = -2 the first cutoff is below the support; x = 0 tests the endpoint itself.
example :
    let P := Measure.infinitePi (fun _ : ℕ ↦ (volume : Measure I))
    let F := fun (x : ℝ) (n : ℕ) ↦ P.real {ω | (n : ℝ) * ((⨆ i : Fin n, (ω i : ℝ)) - 1) ≤ x}
    Tendsto (F (-2)) atTop (𝓝 (Real.exp (-2))) ∧ Tendsto (F 0) atTop (𝓝 1) := by
  intro P F
  let X := fun (i : ℕ) (ω : ℕ → I) ↦ (ω i : ℝ)
  have hind : iIndepFun X P :=
    iIndepFun_infinitePi (X := fun _ : ℕ ↦ ((↑) : I → ℝ)) (fun _ ↦ measurable_subtype_coe)
  have hu (i : ℕ) : pdf.IsUniform (X i) (Set.Icc (0 : ℝ) 1) P := by
    have h := unitInterval.measurePreserving_coe.comp
      (measurePreserving_eval_infinitePi (fun _ : ℕ ↦ (volume : Measure I)) i)
    simpa [pdf.IsUniform, ProbabilityTheory.cond, Real.volume_Icc] using! h.hasLaw
  have h := uniform_maximum_endpoint_limit P X (fun i ↦ measurable_subtype_coe.comp
    (measurable_pi_apply i)) hind hu
  exact ⟨h (-2) (by norm_num), by simpa only [Real.exp_zero] using h 0 le_rfl⟩
