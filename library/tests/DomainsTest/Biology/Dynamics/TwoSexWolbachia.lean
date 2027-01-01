/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import all Domains.Biology.Dynamics.TwoSexWolbachia

/-! # Boundary checks for the two-sex Wolbachia model -/

open Domains.Biology.Dynamics.TwoSexWolbachia

variable (p : WolbachiaParameters)

example (hv : p.vw = 0) : p.infectedEggNumber / p.uninfectedEggNumber = 0 := by
  rw [p.eggNumberRatio_eq, hv, zero_mul, zero_div]

example (hv : p.vw = 1) (b : ℝ) : p.twoSexCoupledField (p.adultBalance 0 b) 0 = 0 := by
  simp [WolbachiaParameters.twoSexCoupledField, WolbachiaParameters.adultBalance, hv]

example (x : Fin 9 → ℝ) (i : Fin 8) :
    p.twoSexFieldWithSterile x i.castSucc = p.twoSexCoupledField (fun j => x j.castSucc) i := by
  exact Fin.snoc_castSucc ..

example (u : ℝ) :
    p.twoSexFieldWithSterile ![0, 0, u, 0, 0, 0, 0, 1, 0] (Fin.last 8) = p.σ * u := by
  unfold WolbachiaParameters.twoSexFieldWithSterile
  rw [Fin.snoc_last]
  simp
