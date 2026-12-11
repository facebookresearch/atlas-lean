/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Complexity.ModulatedStabilityEnergyRecovery
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith

open BooleanCube Finset
open scoped BigOperators

example {n : ℕ} (r : ℝ) (hr : r∈Set.Ioo (0:ℝ) 1) (f g : BoolCube n → ℝ)
    (eq : ∀ T,boolNoiseStab r (fun x => f x*cubeChi n T x)=
      boolNoiseStab r (fun x => g x*cubeChi n T x)) (S : Finset (Fin n)) :
    boolFourierCoeff n f S^2=boolFourierCoeff n g S^2 := by
  have u := (modulated_stability_energy_recovery r hr f).2 S
  have v := (modulated_stability_energy_recovery r hr g).2 S
  dsimp only at u v
  simp_rw [eq] at u; exact u.trans v.symm
