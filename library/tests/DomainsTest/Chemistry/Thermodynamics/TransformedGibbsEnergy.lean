/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import Domains.Chemistry.Thermodynamics.TransformedGibbsEnergy
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Tests for the two biochemical Gibbs transforms
-/

open Chemistry.Thermodynamics Chemistry.SolutionComposition Domains.Chemistry.Thermodynamics

namespace DomainsTest.Chemistry.Thermodynamics

noncomputable section

-- Two particles per mole in these test units; one mole per litre for each species.
private def mixture (F : FundamentalRelation 3) : BufferedState 3 where
  relation := F
  state := (1, 1, fun _ => 2)
  domain := ⟨one_pos, one_pos, fun _ => by norm_num⟩
  avogadro := 2
  avogadro_pos := by norm_num
  gasConstant := 1
  gasConstant_pos := one_pos
  ionicStrength := 1
  hydrogen := 0
  hydrogenCount := ![1, 0, 4]
  hydrogen_self := rfl
  hydrogenStandard := 2
  standard_zero := fun h => (one_ne_zero h).elim

private def second (F : FundamentalRelation 3) : (mixture F).Magnesium where
  ion := 1
  count := ![0, 1, 2]
  count_self := rfl
  count_hydrogen := rfl
  hydrogen_ion := rfl
  standard := 3

-- The bound species loses 4 × 2 + 2 × 3, and the free ions lose 2 and 3 respectively.
example (F : FundamentalRelation 3) :
    (mixture F).transformedChemPot (second F) 2 = (mixture F).molarPotential 2 - 14 ∧
    (mixture F).transformedGibbsEnergy (second F) =
      (∑ j, (mixture F).molarPotential j) - 19 := by
  rw [BufferedState.transformedGibbsEnergy_eq_sum]
  norm_num [BufferedState.transformedChemPot, BufferedState.transformedPotentialPH,
    BufferedState.reservoirPotential, BufferedState.ionScale, BufferedState.moles,
    molarity, mixture, second, Fin.sum_univ_succ, Real.logb]
  constructor <;> ring

-- Only the free hydrogen ion is present. No dummy species or zero mole amount is needed.
private def hydrogenOnly : BufferedState 1 where
  relation := idealGas 1 0 one_pos
  state := (1, 1, fun _ => 10)
  domain := ⟨one_pos, one_pos, fun _ => by norm_num⟩
  avogadro := 1
  avogadro_pos := one_pos
  gasConstant := 1
  gasConstant_pos := one_pos
  ionicStrength := 0
  hydrogen := 0
  hydrogenCount := fun _ => 1
  hydrogen_self := rfl
  hydrogenStandard := 0
  standard_zero := fun _ => rfl

example : hydrogenOnly.ionScale 0 = -1 := by
  norm_num [BufferedState.ionScale, BufferedState.moles, hydrogenOnly, molarity,
    Real.logb, (Real.log_pos (by norm_num : (1 : ℝ) < 10)).ne']

example : hydrogenOnly.transformedGibbsPH = hydrogenOnly.transformedPotentialPH 0 * 10 := by
  rw [BufferedState.transformedGibbsPH_eq_sum, Fin.sum_univ_one]
  simp [BufferedState.moles, hydrogenOnly]

end

end DomainsTest.Chemistry.Thermodynamics
