/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Biology.CancerGenomics.GoOrGrowEntropy.Testing

/-!
# A time-dependent test without a terminal mesh constraint

The discrete discrepancy converges to zero even if the terminal time is not a grid point.
-/

open MeasureTheory Filter Topology
open MathlibExt.Analysis.SobolevMorreyWanted.Analysis.SobolevMorreyProblem (E)
open Domains.Biology.CancerGenomics.GoOrGrowHaptotaxis
open Domains.Biology.CancerGenomics.GoOrGrowHaptotaxis.EntropyModel

example {n : ℕ} {M : EntropyModel n} {P : M.Probes} {F : M.Approximation P}
    {m₀ p₀ v₀ : E n → ℝ} (hr : Refines F m₀ p₀ v₀) {T : ℝ} (hT : 0 < T)
    {ψ : E n → ℝ → ℝ} (hψ : IsTestFunction T ψ) (c : Component) :
    Tendsto (fun l => -(∫ z, F.density true c l z * deriv (ψ z.1) z.2 ∂M.cylinder T) -
      ((F.path l).u 0).moment c (fun x => ψ x 0) - ∫ z, F.sampled c ψ l z ∂M.cylinder T)
      atTop (𝓝 0) := by
  apply (F.vanishing_defect hr hT hψ c).congr'
  filter_upwards [F.discrete_test hT hψ c] with l hl
  rw [hl, add_sub_cancel_left]
