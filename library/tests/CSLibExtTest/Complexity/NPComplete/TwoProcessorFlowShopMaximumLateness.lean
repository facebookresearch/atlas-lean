/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Complexity.NPComplete.TwoProcessorFlowShopMaximumLateness
import Mathlib.Tactic.FinCases

/-!
# Tests for two-processor flow-shop maximum lateness

The schedules exercise both orders of non-overlap, precedence, and the lateness bound.
-/

open MetaMathlibExt BitstringEncoding
open MetaMathlibExt.Complexity.NPComplete.TwoProcessorFlowShopMaximumLateness

private def yesInstance : TwoProcessorFlowShopMaximumLatenessInstance :=
  ([(8, 4, 16), (4, 8, 24), (4, 8, 24)], 0, 0)

private theorem yes_feasible : TwoProcessorFlowShopMaximumLatenessFeasible yesInstance := by
  let p : Job yesInstance → ℕ := Fin.cases 4 (Fin.cases 0 (fun _ => 12))
  let q : Job yesInstance → ℕ := Fin.cases 12 (Fin.cases 4 (fun _ => 16))
  refine ⟨p, q, ?_, ?_, ?_, ?_⟩
  · intro i j hij
    fin_cases i <;> fin_cases j <;> try exact (hij rfl).elim
    all_goals decide
  · intro i j hij
    fin_cases i <;> fin_cases j <;> try exact (hij rfl).elim
    all_goals decide
  · intro j
    fin_cases j <;> decide
  · intro j
    fin_cases j <;> decide

example : twoProcessorFlowShopMaximumLatenessDec (bitEncode yesInstance) = true := by
  classical
  simp [twoProcessorFlowShopMaximumLatenessDec, WellFormed, yes_feasible]

example : ¬ TwoProcessorFlowShopMaximumLatenessFeasible ([(2, 3, 4)], 0, 0) := by
  rintro ⟨p, q, _, _, hf, hl⟩
  have h := hf 0
  have k := hl 0
  simp only [time₁, time₂, dueDate, List.get_eq_getElem, Fin.val_zero,
    List.getElem_cons_zero, Nat.add_zero] at h k
  omega

private theorem sat_yes : Cslib.CookLevin.satDec
    (Cslib.CookLevin.encodeCNF [[(0, true)], [(1, false)]]) = true := by
  classical
  have hs : Cslib.CookLevin.CNFSat [[(0, true)], [(1, false)]] := by
    refine ⟨fun n => decide (n = 0), ?_⟩
    simp
  exact ite_eq_left ⟨_, rfl, hs⟩

private theorem sat_no : Cslib.CookLevin.satDec
    (Cslib.CookLevin.encodeCNF [[(0, true)], [(0, false)]]) = false := by
  classical
  apply ite_eq_right
  rintro ⟨φ, he, hs⟩
  have hφ := Cslib.CookLevin.encodeCNF_injective he
  subst φ
  obtain ⟨v, hv⟩ := hs
  have h₁ := hv [(0, true)] (by simp)
  have h₂ := hv [(0, false)] (by simp)
  simp only [List.mem_singleton, Prod.mk.injEq] at h₁ h₂
  simp_all

example : ∃ f : List Bool → List Bool,
    Cslib.Complexity.IsPolyTime f ∧
    twoProcessorFlowShopMaximumLatenessDec
      (f (Cslib.CookLevin.encodeCNF [[(0, true)], [(1, false)]])) = true ∧
    twoProcessorFlowShopMaximumLatenessDec
      (f (Cslib.CookLevin.encodeCNF [[(0, true)], [(0, false)]])) = false ∧
    ∀ x, Cslib.CookLevin.satDec x = twoProcessorFlowShopMaximumLatenessDec (f x) := by
  obtain ⟨f, hf, he⟩ := satDec_polyManyOneRed_twoProcessorFlowShopMaximumLateness
  exact ⟨f, hf, (he _).symm.trans sat_yes, (he _).symm.trans sat_no, he⟩

example : ∃ f : List Bool → List Bool,
    Cslib.Complexity.IsPolyTime f ∧ twoProcessorFlowShopMaximumLatenessDec (f []) = false := by
  classical
  obtain ⟨f, hf, he⟩ := satDec_polyManyOneRed_twoProcessorFlowShopMaximumLateness
  refine ⟨f, hf, (he []).symm.trans ?_⟩
  simp [Cslib.CookLevin.satDec, Cslib.CookLevin.SATLang, Cslib.CookLevin.IsSATEncoded,
    Cslib.CookLevin.encodeCNF]

example : TwoProcessorFlowShopMaximumLatenessFeasible ([(2, 3, 6)], 1, 2) := by
  refine ⟨fun _ => 0, fun _ => 2, ?_, ?_, ?_, ?_⟩
  · intro i j hij
    fin_cases i
    fin_cases j
    exact (hij rfl).elim
  · intro i j hij
    fin_cases i
    fin_cases j
    exact (hij rfl).elim
  · intro i
    fin_cases i
    decide
  · intro i
    fin_cases i
    decide
