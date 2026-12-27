/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Biology.PopulationDynamics.JuvenileAdultDelay
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Tactic.NormNum

/-!
# Tests for the juvenile–adult delay system and its reduced characteristic equation
-/

open JuvenileAdultDelay

namespace DomainsTest.JuvenileAdultDelay

private noncomputable def exampleModel : Model := ⟨2, 4, 1, 3, 2, 1, fun R _ => R⟩

-- The maturation flux uses both delayed coordinates and enters the classes with opposite signs.
example : exampleModel.field (fun t x => t + x.1) (· + ·) 1 (2, 3, 4) (fun _ => (5, 7, 2)) =
    (-19, 13 - 20 * Real.exp (-1), 20 * Real.exp (-1) - 12) := by
  norm_num [exampleModel, Model.field]

-- The predator-free constant state at carrying capacity solves the system with unit delay.
example : exampleModel.IsSolution (fun _ x => x.1) (fun _ A => A)
    (fun _ => (4, 0, 0)) (fun _ => (4, 0, 0)) := by
  refine ⟨by norm_num [exampleModel], fun _ _ => rfl, continuousOn_const, fun t _ => ?_⟩
  convert hasDerivWithinAt_const t (Set.Ici t) ((4, 0, 0) : ℝ × ℝ × ℝ) using 1
  norm_num [exampleModel, Model.field, Prod.ext_iff]

example : exampleModel.adultCoefficients (· + ·) id 2 4 = ⟨1, 1, 3, 4, 4, 80⟩ := by
  norm_num [exampleModel, Model.adultCoefficients, deriv_add_const, deriv_const_add]

-- At zero delay this characteristic function is z² + 1. The discriminant bound is sharp.
private noncomputable def boundary : CharacteristicData := ⟨0, 1, 1, 1, 2, 2⟩

example : boundary.characteristic Complex.I = 0 ∧ boundary.M < 0 ∧
    -(boundary.M ^ 2) / 4 = boundary.N := by
  constructor
  · norm_num [boundary, CharacteristicData.characteristic, CharacteristicData.P,
      CharacteristicData.Q, Complex.I_sq]
  · norm_num [boundary, CharacteristicData.M, CharacteristicData.N]

-- An excluded zero root can have M positive and N zero.
example : ∃ c : CharacteristicData, c.characteristic 0 = 0 ∧ 0 < c.M ∧ c.N = 0 := by
  refine ⟨⟨0, 1, 1, 1, 1, 0⟩, ?_⟩
  norm_num [CharacteristicData.characteristic_zero_iff, CharacteristicData.M, CharacteristicData.N]

end DomainsTest.JuvenileAdultDelay
