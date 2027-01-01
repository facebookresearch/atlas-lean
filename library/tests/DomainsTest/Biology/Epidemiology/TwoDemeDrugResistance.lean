/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Biology.Epidemiology.TwoDemeDrugResistance
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! # Tests for the two-deme drug resistance model -/

namespace DomainsTest.Biology.Epidemiology.TwoDemeDrugResistance

open Domains.Biology.Epidemiology.TwoDemeDrugResistance

-- A full untreated deme is allowed, but two infections cannot occupy the same host.
example : (![1, 0], ![0, 1]) ∈ stateSpace := by
  norm_num [stateSpace, Fin.forall_fin_two]

example : (![1, 0], ![1, 0]) ∉ stateSpace := by
  norm_num [stateSpace, Fin.forall_fin_two]

-- Sensitive infection arriving in the untreated deme is reduced at the treated donor.
example (κ β g ε c w : ℝ) :
    (field κ β g ε c (![0, w], 0)).1 0 = β * (1 - ε) * w / 2 := by
  simp [field, sensitiveInfections, Matrix.mulVec, Matrix.vecHead, Matrix.vecTail]
  ring

-- With no coupling, neither strain enters an uninfected treated deme.
example (κ g ε c w r : ℝ) :
    let y := field κ 0 g ε c (![w, 0], ![r, 0])
    y.1 1 = 0 ∧ y.2 1 = 0 := by
  simp [field, sensitiveInfections, resistantInfections, Matrix.mulVec, Matrix.vecHead,
    Matrix.vecTail]

-- Exact coexistence equilibrium at efficacy 0.9 and coupling ratio 1/9; no stability claim.
example :
    let x : State := (![3 / 10, 1 / 22], ![1 / 10, 7 / 30])
    x ∈ stateSpace ∧ (∀ i, 0 < x.1 i ∧ 0 < x.2 i) ∧
      field 2 (2 / 9) (119 / 198) (9 / 10) (9 / 44) x = 0 := by
  norm_num [stateSpace, Fin.forall_fin_two, field, sensitiveInfections, resistantInfections,
    Prod.ext_iff, funext_iff, Matrix.mulVec, Matrix.vecHead, Matrix.vecTail]

end DomainsTest.Biology.Epidemiology.TwoDemeDrugResistance
