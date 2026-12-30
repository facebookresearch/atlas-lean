/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Complexity.NPComplete.SingleServerTwoMachinesUnitSetupMaxLatenessSatDecPolyManyOneRedSingleServerTwoMachinesUnitSetupMaxLateness

/-!
# A single polynomial map distinguishes consistent and conflicting unit clauses
-/

open Cslib.CookLevin
open MetaMathlibExt.Complexity.NPComplete.SingleServerTwoMachinesUnitSetupMaxLateness

example : ∃ f : List Bool → List Bool, Cslib.Complexity.IsPolyTime f ∧
    singleServerTwoMachinesUnitSetupMaxLatenessDec
      (f (encodeCNF [[(3, true)], [(4, false)]])) = true ∧
    singleServerTwoMachinesUnitSetupMaxLatenessDec
      (f (encodeCNF [[(3, true)], [(3, false)]])) = false ∧
    singleServerTwoMachinesUnitSetupMaxLatenessDec (f []) = false := by
  classical
  obtain ⟨f, hf, he⟩ := satDec_polyManyOneRed_singleServerTwoMachinesUnitSetupMaxLateness
  refine ⟨f, hf, ?_, ?_, ?_⟩
  · rw [← he, satDec, ite_eq_left]
    exact ⟨_, rfl, fun k => k == 3, by simp⟩
  · rw [← he, satDec, ite_eq_right]
    rintro ⟨φ, h, v, hv⟩
    obtain rfl := encodeCNF_injective h
    have h₁ := hv [(3, true)] (by simp)
    have h₂ := hv [(3, false)] (by simp)
    simp at h₁ h₂
    simp_all
  · rw [← he, satDec, ite_eq_right]
    rintro ⟨φ, h, -⟩
    simp [encodeCNF] at h
