/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Complexity.NPComplete.StaffSchedulingSatDecPolyManyOneRedStaffScheduling
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.IntervalCases

/-! # Tests for SAT reduction to STAFF SCHEDULING -/

open MetaMathlibExt.Complexity.NPComplete.StaffScheduling

example : WellFormed (3, 2, [[true, true, false], [true, false, true]], [0, 1, 1], 2) := by
  unfold WellFormed
  decide

example : StaffSchedulingFeasible
    (3, 2, [[true, true, false], [true, false, true]], [0, 1, 1], 2) := by
  refine ⟨fun _ => 1, ?_, ?_⟩
  · decide
  · intro j hj
    interval_cases j <;> decide

example : ¬ StaffSchedulingFeasible
    (3, 2, [[true, true, false], [true, false, true]], [0, 1, 1], 1) := by
  rintro ⟨f, hb, hr⟩
  have h₁ := hr 1 (by decide)
  have h₂ := hr 2 (by decide)
  simp [Fin.sum_univ_two] at hb h₁ h₂
  omega

example : staffSchedulingDec [] = false := rfl

example : staffSchedulingDec (MetaMathlibExt.BitstringEncoding.bitEncode
    ((0, 1, [], [], 0) : StaffSchedulingInstance)) = false := by
  classical
  simp [staffSchedulingDec, WellFormed]

open Cslib.CookLevin MetaMathlibExt.ComplexityTheory

private theorem sat_encode_iff (φ : CNF) : satDec (encodeCNF φ) = true ↔ CNFSat φ := by
  classical
  constructor
  · intro ht
    have hmem : encodeCNF φ ∈ SATLang := by
      by_contra h
      simp only [satDec, ite_eq_right h] at ht
      cases ht
    obtain ⟨ψ, he, hs⟩ := hmem
    exact encodeCNF_injective he ▸ hs
  · intro hs
    have hmem : encodeCNF φ ∈ SATLang := ⟨φ, rfl, hs⟩
    simp only [satDec, ite_eq_left hmem]

-- The same polynomial-time function handles satisfiable formulas, contradictions,
-- and strings with an incomplete unary header.
example : ∃ reduce : List Bool → List Bool, IsPolyTime reduce ∧
    staffSchedulingDec (reduce (encodeCNF [[(0, true)], [(1, false)]])) = true ∧
    staffSchedulingDec (reduce (encodeCNF [[(0, true)], [(0, false)]])) = false ∧
    staffSchedulingDec (reduce [true]) = false ∧
    ∀ x, satDec x = staffSchedulingDec (reduce x) := by
  classical
  obtain ⟨reduce, hp, hc⟩ := satDec_polyManyOneRed_staffScheduling
  refine ⟨reduce, hp, ?_, ?_, ?_, hc⟩
  · rw [← hc, sat_encode_iff]
    exact ⟨fun j => decide (j = 0), by simp⟩
  · rw [← hc, Bool.eq_false_iff]
    intro h
    obtain ⟨v, hv⟩ := (sat_encode_iff _).mp h
    have h₁ := hv [(0, true)] (by simp)
    have h₂ := hv [(0, false)] (by simp)
    simp only [List.mem_singleton, Prod.mk.injEq] at h₁ h₂
    obtain ⟨_, _, ⟨rfl, rfl⟩, h₁⟩ := h₁
    obtain ⟨_, _, ⟨rfl, rfl⟩, h₂⟩ := h₂
    cases h₁.symm.trans h₂
  · rw [← hc, Bool.eq_false_iff]
    intro h
    have hx : [true] ∈ SATLang := by
      by_contra hm
      simp only [satDec, ite_eq_right hm] at h
      cases h
    obtain ⟨φ, he, _⟩ := hx
    have hd := congrArg decodeCNF he
    have hbad : decodeCNF [true] = none := rfl
    rw [decodeCNF_encodeCNF, hbad] at hd
    cases hd
