/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Complexity.NPComplete.RobotFlowShopEqualProcessingSatDecPolyManyOneRedRobotFlowShopEqualProcessing
import CSLibExt.Computability.Complexity.DenseToBinary

/-!
# Tests for the reduction from SAT to robot flow-shop scheduling
-/

open Cslib.CookLevin
open Cslib.Complexity.DenseSAT.ToBinary (satDec_encodeCNF)
open MetaMathlibExt.Complexity.NPComplete.RobotFlowShopEqualProcessing

private def positive : CNF := [[(2, true), (4, false)], [(2, false)]]

private def negative : CNF := [[(2, true)], [(2, false)]]

example : ∃ f : List Bool → List Bool, Cslib.Complexity.IsPolyTime f ∧
    robotFlowShopEqualProcessingDec (f (encodeCNF positive)) = true ∧
    robotFlowShopEqualProcessingDec (f (encodeCNF negative)) = false ∧
    robotFlowShopEqualProcessingDec (f []) = false := by
  obtain ⟨f, hf, he⟩ := satDec_polyManyOneRed_robotFlowShopEqualProcessing
  refine ⟨f, hf, ?_, ?_, ?_⟩
  · rw [← he, satDec_encodeCNF]
    refine ⟨fun _ => false, ?_⟩
    intro c hc
    simp only [positive, List.mem_cons, List.not_mem_nil, or_false] at hc
    rcases hc with rfl | rfl
    · exact ⟨4, false, by simp, rfl⟩
    · exact ⟨2, false, by simp, rfl⟩
  · rw [← he, Bool.eq_false_iff, ne_eq, satDec_encodeCNF]
    rintro ⟨v, hv⟩
    have hp := hv [(2, true)] (by simp [negative])
    have hn := hv [(2, false)] (by simp [negative])
    simp at hp hn
    simp [hp] at hn
  · rw [← he]
    have h : [] ∉ SATLang := by
      rintro ⟨φ, hφ, _⟩
      have := encodeCNF_length φ
      rw [hφ, List.length_nil] at this
      omega
    simp [satDec, h]
