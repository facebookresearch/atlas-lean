/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import PhyslibExt.EarthScience.BudykoSellersEnergyBalance
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

namespace PhyslibExtTest.EarthScience.BudykoSellersEnergyBalance

open _root_.EarthScience
open Set
open scoped Topology

private noncomputable def model (α : ℝ → ℝ) (hαmem : ∀ t, α t ∈ Icc 0 1)
    (hαcont : Continuous α) (hαmono : Antitone α) : BudykoSellersModel where
  heatCapacity := 2
  heatCapacity_pos := by norm_num
  solarConstant := 8
  solarConstant_pos := by norm_num
  outgoingIntercept := 1
  outgoingIntercept_pos := by norm_num
  outgoingSlope := 1
  outgoingSlope_pos := by norm_num
  albedo := α
  albedo_mem := hαmem
  albedo_continuous := hαcont
  albedo_antitone := hαmono

private noncomputable def constantAlbedo : BudykoSellersModel :=
  model (fun _ => 0) (by intro t; norm_num) continuous_const (fun _ _ _ => le_rfl)

-- With constant zero albedo, the forcing is S/4; unit temperature balances the outgoing flux.
example : constantAlbedo.meanSolarInput = 2 := by
  norm_num [constantAlbedo, model, BudykoSellersModel.meanSolarInput]

example : constantAlbedo.IsSolutionOn (fun _ => 1) (Ici 0) := by
  intro t ht
  have hd : HasDerivWithinAt (fun _ : ℝ => (1 : ℝ)) 0 (Ici 0) t :=
    (hasDerivAt_const t (1 : ℝ)).hasDerivWithinAt
  change HasDerivWithinAt (fun _ : ℝ => (1 : ℝ))
    (constantAlbedo.netFlux 1 / constantAlbedo.heatCapacity) (Ici 0) t
  have hrate : constantAlbedo.netFlux 1 / constantAlbedo.heatCapacity = 0 := by
    norm_num [constantAlbedo, model, BudykoSellersModel.netFlux, BudykoSellersModel.meanSolarInput]
  rw [hrate]
  exact hd

private noncomputable def clipped (t : ℝ) : ℝ := min 1 (max 0 (1 / 2 - t / 4))

private noncomputable def varyingAlbedo : BudykoSellersModel :=
  model clipped
    (fun _ => ⟨le_min zero_le_one (le_max_left _ _), min_le_left _ _⟩)
    (continuous_const.min (continuous_const.max
      (continuous_const.sub (continuous_id.div_const 4))))
    (fun _ _ h => min_le_min_left _ (max_le_max_left _ (by linarith)))

-- A nonconstant albedo changes the slope, even though the parameters C, S, A and B are unchanged.
private theorem varying_eq : varyingAlbedo.IsEquilibrium 0 := by
  norm_num [varyingAlbedo, model, clipped, BudykoSellersModel.IsEquilibrium,
    BudykoSellersModel.netFlux, BudykoSellersModel.meanSolarInput]

example : deriv varyingAlbedo.netFlux 0 = -1 / 2 := by
  let f : ℝ → ℝ := fun t => 1 / 2 - t / 4
  have hc : Continuous f := continuous_const.sub (continuous_id.div_const 4)
  have hl := continuousAt_const.eventually_lt hc.continuousAt (show 0 < f 0 by norm_num [f])
  have hh := hc.continuousAt.eventually_lt continuousAt_const (show f 0 < 1 by norm_num [f])
  have hagree : clipped =ᶠ[𝓝 0] f := by
    filter_upwards [hl, hh] with t hlo hhi
    change min 1 (max 0 (f t)) = f t
    rw [max_eq_right hlo.le, min_eq_right hhi.le]
  have hd : HasDerivAt f (-(1 / 4)) 0 := by
    simpa only [id_eq] using ((hasDerivAt_id (0 : ℝ)).div_const 4).const_sub (1 / 2)
  have hcl := hd.congr_of_eventuallyEq hagree
  have hα : DifferentiableAt ℝ varyingAlbedo.albedo 0 := hcl.differentiableAt
  have hs := (varyingAlbedo.equilibrium_feedback varying_eq hα).1.deriv
  change deriv varyingAlbedo.netFlux 0 =
    -varyingAlbedo.meanSolarInput * deriv clipped 0 - 1 at hs
  rw [hcl.deriv] at hs
  calc
    deriv varyingAlbedo.netFlux 0 = -varyingAlbedo.meanSolarInput * (-(1 / 4)) - 1 := hs
    _ = -1 / 2 := by norm_num [varyingAlbedo, model, BudykoSellersModel.meanSolarInput]

end PhyslibExtTest.EarthScience.BudykoSellersEnergyBalance
