/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Complexity.NPComplete.RobotFlowShopUnitWeightedLateJobsHardness
import CSLibExt.Computability.Complexity.DenseToBinary

/-!
# Tests for the SAT reduction to the unit robot flow shop with weighted late jobs
-/

open Cslib.CookLevin
open Cslib.Complexity.DenseSAT.ToBinary (satDec_encodeCNF)
open MetaMathlibExt.Complexity.NPComplete.RobotFlowShopUnitWeightedLateJobs

-- The empty conjunction is true, an empty clause is false, and a truncated length is invalid.
example : ∃ f : List Bool → List Bool, Cslib.Complexity.IsPolyTime f ∧
    robotFlowShopUnitWeightedLateJobsDec (f (encodeCNF [])) = true ∧
    robotFlowShopUnitWeightedLateJobsDec (f (encodeCNF [[]])) = false ∧
    robotFlowShopUnitWeightedLateJobsDec (f [true]) = false := by
  obtain ⟨f, hf, correct⟩ := satDec_polyManyOneRed_robotFlowShopUnitWeightedLateJobs
  refine ⟨f, hf, ?_, ?_, ?_⟩
  · rw [← correct, satDec_encodeCNF]
    exact ⟨fun _ => false, by simp⟩
  · rw [← correct, Bool.eq_false_iff, ne_eq, satDec_encodeCNF]
    rintro ⟨v, hv⟩
    obtain ⟨_, _, h, _⟩ := hv [] (by simp)
    exact List.not_mem_nil h
  · have bad : [true] ∉ SATLang := by
      rintro ⟨φ, h, _⟩
      have hd := (decodeCNF_eq_some_iff [true] φ).mpr h.symm
      have : decodeCNF [true] = none := rfl
      rw [this] at hd
      contradiction
    rw [← correct, satDec, ite_eq_right bad]
