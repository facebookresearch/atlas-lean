/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Complexity.NPComplete.TemporalConstraintSatisfactionSatDecPolyManyOneRedTemporalConstraintSatisfaction
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith

/-!
# Tests for SAT reducing to temporal constraint satisfaction

The reduction supplies a polynomial-time map preserving both acceptance and rejection.
Concrete networks exercise unary and binary constraints and malformed input.
-/

open MetaMathlibExt.Complexity.NPComplete.TemporalConstraintSatisfaction
open MetaMathlibExt.BitstringEncoding

example : ∃ f : List Bool → List Bool, Cslib.Complexity.IsPolyTime f ∧
    temporalConstraintSatisfactionDec
      (f (Cslib.CookLevin.encodeCNF [[(0, true), (1, false)]])) = true ∧
    temporalConstraintSatisfactionDec
      (f (Cslib.CookLevin.encodeCNF [[(0, true)], [(0, false)]])) = false := by
  classical
  obtain ⟨f, hp, h⟩ := satDec_polyManyOneRed_temporalConstraintSatisfaction
  refine ⟨f, hp, ?_, ?_⟩
  · rw [← h]
    apply ite_eq_left
    refine ⟨[[(0, true), (1, false)]], rfl, fun _ => true, ?_⟩
    intro C hC
    obtain rfl : C = [(0, true), (1, false)] := by simpa using hC
    exact ⟨0, true, by simp, rfl⟩
  · rw [← h]
    apply ite_eq_right
    rintro ⟨φ, hφ, v, hv⟩
    have he := Cslib.CookLevin.encodeCNF_injective hφ
    subst φ
    have ht := hv [(0, true)] (by simp)
    have hf := hv [(0, false)] (by simp)
    obtain ⟨x, b, hm, hx⟩ := ht
    obtain ⟨rfl, rfl⟩ : x = 0 ∧ b = true := by simpa using hm
    obtain ⟨y, c, hm, hy⟩ := hf
    obtain ⟨rfl, rfl⟩ : y = 0 ∧ c = false := by simpa using hm
    rw [hx] at hy
    cases hy

private def zero : Endpoint := (0, 0, 1)

private def one : Endpoint := (1, 0, 1)

private def two : Endpoint := (2, 0, 1)

private def consistent : TemporalConstraintSatisfactionInstance :=
  (2, [(0, [(zero, zero), (two, two)]), (1, [(one, one)])], [(0, 1, [(one, one)])])

private theorem consistent_wellFormed : WellFormed consistent := by
  simp only [WellFormed, consistent, List.forall_mem_cons, List.mem_nil_iff, false_imp_iff,
    implies_true, and_true]
  norm_num [IntervalOK, Endpoint.val, zero, one, two]

private theorem consistent_feasible : TemporalConstraintSatisfactionFeasible consistent := by
  refine ⟨fun n => if n = 0 then 0 else 1, ?_, ?_⟩
  · simp only [consistent, List.forall_mem_cons, List.mem_nil_iff, false_imp_iff,
      implies_true, and_true]
    refine ⟨⟨(zero, zero), by simp, ?_⟩, ⟨(one, one), by simp, ?_⟩⟩ <;>
      norm_num [Endpoint.val, zero, one]
  · simp only [consistent, List.forall_mem_cons, List.mem_nil_iff, false_imp_iff,
      implies_true, and_true]
    exact ⟨(one, one), by simp, by norm_num [Endpoint.val, one]⟩

example : WellFormed consistent ∧ TemporalConstraintSatisfactionFeasible consistent :=
  ⟨consistent_wellFormed, consistent_feasible⟩

example : temporalConstraintSatisfactionDec (bitEncode consistent) = true := by
  classical
  simp only [temporalConstraintSatisfactionDec, bitDecode_bitEncode, decide_eq_true_eq]
  exact ⟨consistent_wellFormed, consistent_feasible⟩

example : ¬ TemporalConstraintSatisfactionFeasible
    (2, [(0, [(zero, zero)]), (1, [(zero, zero)])], [(0, 1, [(one, one)])]) := by
  rintro ⟨X, hu, hb⟩
  have h0 := hu (0, [(zero, zero)]) (by simp)
  have h1 := hu (1, [(zero, zero)]) (by simp)
  have h01 := hb (0, 1, [(one, one)]) (by simp)
  norm_num [InSome, Endpoint.val, zero, one] at h0 h1 h01
  linarith

example : ¬ WellFormed (1, [(1, [(zero, one)])], []) := by
  simp [WellFormed]

example : temporalConstraintSatisfactionDec [] = false := by
  rfl

example : TemporalConstraintSatisfactionFeasible
    (2, [(0, [(zero, zero)]), (1, [(one, one)])],
      [(0, 0, [(zero, zero)]), (1, 0, [((0, 1, 1), (0, 1, 1))])]) := by
  refine ⟨fun n => if n = 0 then 0 else 1, ?_, ?_⟩
  · simp only [List.forall_mem_cons, List.mem_nil_iff, false_imp_iff, implies_true, and_true]
    refine ⟨⟨(zero, zero), by simp, ?_⟩, ⟨(one, one), by simp, ?_⟩⟩ <;>
      norm_num [Endpoint.val, zero, one]
  · simp only [List.forall_mem_cons, List.mem_nil_iff, false_imp_iff, implies_true, and_true]
    refine ⟨⟨(zero, zero), by simp, ?_⟩, ⟨((0, 1, 1), (0, 1, 1)), by simp, ?_⟩⟩ <;>
      norm_num [Endpoint.val, zero]
