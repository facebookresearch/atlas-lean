/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Complexity.NPComplete.IntegralFlowBundlesUnitCapacitiesIntegralFlowBundlesUnitCapacitiesMemNP
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.FinCases

/-! # Tests for NP membership of unit-capacity integral flow with bundles -/

namespace CSLibExtTest.Complexity.NPComplete.IntegralFlowBundlesUnitCapacities

open MetaMathlibExt.BitstringEncoding
open MetaMathlibExt.Complexity.NPComplete.IntegralFlowBundlesUnitCapacities
open MetaMathlibExt.Complexity.NPComplete.IntegralFlowBundles
  (IntegralFlowBundlesInstance IntegralFlowBundlesFeasible bundleFlow)
open scoped BigOperators

private def pathInstance : IntegralFlowBundlesInstance :=
  (3, [(0, 1), (1, 2), (0, 2)], 0, 2,
    [([(0, 1), (0, 2), (0, 1)], 1), ([(1, 2), (0, 2)], 1)], 1)

example : ∃ p : Polynomial ℕ, ∃ verify : List Bool × List Bool → Bool,
    Cslib.Complexity.IsPolyTime verify ∧
      ∃ w, w.length ≤ p.eval (bitEncode pathInstance).length ∧
        verify (bitEncode pathInstance, w) = true := by
  obtain ⟨p, verify, hp, h⟩ := integralFlowBundlesUnitCapacities_mem_NP
  refine ⟨p, verify, hp, (h _).mp ?_⟩
  simp only [integralFlowBundlesUnitCapacitiesDec, bitDecode_bitEncode, decide_eq_true_eq]
  refine ⟨⟨⟨⟨by decide, ?_⟩, by decide, by decide, ?_, ?_, by decide⟩, ?_⟩, ?_⟩
  · intro a ha
    simp only [pathInstance, List.mem_cons, List.not_mem_nil, or_false] at ha
    rcases ha with rfl | rfl | rfl <;> decide
  · intro b hb
    simp only [pathInstance, List.mem_cons, List.not_mem_nil, or_false] at hb
    rcases hb with rfl | rfl <;> refine ⟨?_, by decide⟩
    all_goals
      intro a ha
      simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
      rcases ha with rfl | rfl | rfl <;> decide
  · intro a ha
    simp only [pathInstance, List.mem_cons, List.not_mem_nil, or_false] at ha
    rcases ha with rfl | rfl | rfl
    · exact ⟨([(0, 1), (0, 2), (0, 1)], 1), by decide, by decide⟩
    · exact ⟨([(1, 2), (0, 2)], 1), by decide, by decide⟩
    · exact ⟨([(1, 2), (0, 2)], 1), by decide, by decide⟩
  · intro b hb
    simp only [pathInstance, List.mem_cons, List.not_mem_nil, or_false] at hb
    rcases hb with rfl | rfl <;> decide
  · let f (u v : Fin 3) : ℕ := if (u.val, v.val) ∈ [(0, 1), (1, 2)] then 1 else 0
    refine ⟨by decide, by decide, f, ?_, ?_, ?_, by decide⟩
    · intro u v huv
      fin_cases u <;> fin_cases v <;> first | decide | exact (huv (by decide)).elim
    · intro b hb
      simp only [pathInstance, List.mem_cons, List.not_mem_nil, or_false] at hb
      rcases hb with rfl | rfl <;> decide
    · intro v hs ht
      fin_cases v <;> first | decide | exact (hs rfl).elim | exact (ht rfl).elim

private def excessiveDemand : IntegralFlowBundlesInstance :=
  (3, [(0, 1), (1, 2), (0, 2)], 0, 2,
    [([(0, 1), (0, 2), (0, 1)], 1), ([(1, 2), (0, 2)], 1)], 2)

private theorem no_demand_two (f : Fin 3 → Fin 3 → ℕ)
    (hf : ∀ u v : Fin 3, ((u : ℕ), (v : ℕ)) ∉ [(0, 1), (1, 2), (0, 2)] → f u v = 0)
    (hc : bundleFlow [(1, 2), (0, 2)] f ≤ 1) :
    ¬ ((2 : ℕ) : ℤ) ≤ (∑ u : Fin 3, (f u 2 : ℤ)) - ∑ w : Fin 3, (f 2 w : ℤ) := by
  intro hnet
  have he : Finset.univ.filter (fun a : Fin 3 × Fin 3 =>
      (a.1.val, a.2.val) ∈ [(1, 2), (0, 2)]) = {(0, 2), (1, 2)} := by decide
  rw [bundleFlow, he, Finset.sum_insert (by decide), Finset.sum_singleton] at hc
  have hzero : f 2 2 = 0 := hf 2 2 (by decide)
  simp only [Fin.sum_univ_three, hzero, Nat.cast_zero] at hnet
  dsimp only at hc
  omega

private theorem excessiveDemand_infeasible : ¬ IntegralFlowBundlesFeasible excessiveDemand := by
  rintro ⟨_, _, f, hf, hcap, -, hnet⟩
  exact no_demand_two f hf (hcap ([(1, 2), (0, 2)], 1) (by simp [excessiveDemand])) hnet

private def oneDistinctArc : IntegralFlowBundlesInstance :=
  (3, [(0, 1), (1, 2), (0, 2)], 0, 2,
    [([(0, 1), (0, 1)], 1), ([(1, 2), (0, 2)], 1)], 1)

example : ∃ p : Polynomial ℕ, ∃ verify : List Bool × List Bool → Bool,
    Cslib.Complexity.IsPolyTime verify ∧
      ∀ x ∈ [[true], bitEncode oneDistinctArc, bitEncode excessiveDemand],
        ∀ w, w.length ≤ p.eval x.length → verify (x, w) = false := by
  obtain ⟨p, verify, hp, h⟩ := integralFlowBundlesUnitCapacities_mem_NP
  refine ⟨p, verify, hp, ?_⟩
  intro x hx w hw
  have hno : integralFlowBundlesUnitCapacitiesDec x = false := by
    simp only [List.mem_cons] at hx
    rcases hx with rfl | rfl | rfl | hnil
    · rfl
    · simp only [integralFlowBundlesUnitCapacitiesDec, bitDecode_bitEncode,
        decide_eq_false_iff_not]
      rintro ⟨hformed, -⟩
      have hc := (hformed.2 ([(0, 1), (0, 1)], 1) (by simp [oneDistinctArc])).2
      revert hc
      decide
    · simp only [integralFlowBundlesUnitCapacitiesDec, bitDecode_bitEncode,
        decide_eq_false_iff_not]
      exact fun ha => excessiveDemand_infeasible ha.2
    · simp at hnil
  cases hv : verify (x, w)
  · rfl
  · have ha := (h x).mpr ⟨w, hw, hv⟩
    simp [hno] at ha

end CSLibExtTest.Complexity.NPComplete.IntegralFlowBundlesUnitCapacities
