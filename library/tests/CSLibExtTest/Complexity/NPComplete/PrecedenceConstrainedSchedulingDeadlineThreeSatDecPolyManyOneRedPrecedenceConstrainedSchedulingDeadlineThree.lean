/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Complexity.NPComplete.PrecedenceConstrainedSchedulingDeadlineThreeSatDecPolyManyOneRedPrecedenceConstrainedSchedulingDeadlineThree
import Mathlib.Tactic.FinCases

/-!
# Tests for SAT reducing to precedence constrained scheduling with deadline 3

The reduction must be polynomial-time, accept a satisfiable formula, and reject both a
contradictory formula and an undecodable string. Concrete tests exercise a three-task chain that
fits the deadline, a four-task chain that does not, a feasible instance whose deadline is not `3`,
and a reflexive precedence constraint.
-/

open MetaMathlibExt.BitstringEncoding
open MetaMathlibExt.Complexity.NPComplete.PrecedenceConstrainedScheduling
open MetaMathlibExt.Complexity.NPComplete.PrecedenceConstrainedSchedulingDeadlineThree
open Cslib.CookLevin

private theorem positive_sat :
    satDec (encodeCNF [[(0, true)], [(1, false)]]) = true := by
  classical
  have hs : CNFSat [[(0, true)], [(1, false)]] := by
    refine ⟨fun n => decide (n = 0), ?_⟩
    intro C hC
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hC
    rcases hC with rfl | rfl
    · exact ⟨0, true, by simp, by simp⟩
    · exact ⟨1, false, by simp, by simp⟩
  have h : encodeCNF [[(0, true)], [(1, false)]] ∈ SATLang :=
    ⟨_, rfl, hs⟩
  simp [satDec, h]

private theorem negative_sat :
    satDec (encodeCNF [[(0, true)], [(0, false)]]) = false := by
  classical
  have hn : ¬ CNFSat [[(0, true)], [(0, false)]] := by
    rintro ⟨v, hv⟩
    obtain ⟨x, b, hmem, heq⟩ := hv [(0, true)] (by simp)
    obtain ⟨y, c, hmem', heq'⟩ := hv [(0, false)] (by simp)
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hmem hmem'
    rcases hmem with ⟨rfl, rfl⟩
    rcases hmem' with ⟨rfl, rfl⟩
    rw [heq] at heq'
    cases heq'
  have h : encodeCNF [[(0, true)], [(0, false)]] ∉ SATLang := by
    rintro ⟨φ, he, hφ⟩
    have he' := encodeCNF_injective he
    subst φ
    exact hn hφ
  simp [satDec, h]

private theorem malformed_sat : satDec [] = false := by
  classical
  have h : [] ∉ SATLang := by
    rintro ⟨φ, hφ, _⟩
    have hl := congrArg List.length hφ
    simp [encodeCNF] at hl
  simp [satDec, h]

example : ∃ reduce : List Bool → List Bool,
    Cslib.Complexity.IsPolyTime reduce ∧
      precedenceConstrainedSchedulingDeadlineThreeDec
        (reduce (encodeCNF [[(0, true)], [(1, false)]])) = true ∧
      precedenceConstrainedSchedulingDeadlineThreeDec
        (reduce (encodeCNF [[(0, true)], [(0, false)]])) = false ∧
      precedenceConstrainedSchedulingDeadlineThreeDec (reduce []) = false := by
  obtain ⟨reduce, hpoly, hcorrect⟩ :=
    satDec_polyManyOneRed_precedenceConstrainedSchedulingDeadlineThree
  exact ⟨reduce, hpoly, (hcorrect _).symm.trans positive_sat,
    (hcorrect _).symm.trans negative_sat, (hcorrect _).symm.trans malformed_sat⟩

/-- A chain `0 < 1 < 2` of three unit tasks on one processor meets the deadline `3`. -/
example : precedenceConstrainedSchedulingDeadlineThreeDec
    (bitEncode (([1, 1, 1], 1, [(0, 1), (1, 2), (0, 2)], 3) :
      PrecedenceConstrainedSchedulingInstance)) = true := by
  classical
  rw [precedenceConstrainedSchedulingDeadlineThreeDec, bitDecode_bitEncode]
  apply decide_eq_true
  have hlen (t : Fin 3) : taskLength ([1, 1, 1], 1, [(0, 1), (1, 2), (0, 2)], 3) t = 1 := by
    fin_cases t <;> rfl
  refine ⟨⟨⟨by simp, by decide, by simp, ?_, by decide⟩, rfl⟩, ?_⟩
  · refine { irrefl := ?_, trans := ?_ }
    · intro t h
      simp [Prec] at h
      omega
    · intro a b c hab hbc
      simp [Prec] at hab hbc ⊢
      omega
  · refine ⟨fun t => t.val, ?_, ?_, ?_⟩
    · intro u
      have hrun : running ([1, 1, 1], 1, [(0, 1), (1, 2), (0, 2)], 3) (fun t => t.val) u =
          Finset.univ.filter (fun t => t.val = u) := by
        ext t
        simp only [running, Finset.mem_filter, Finset.mem_univ, true_and, hlen]
        omega
      rw [hrun]
      apply Finset.card_le_one.mpr
      intro a ha b hb
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ha hb
      exact Fin.ext (ha.trans hb.symm)
    · intro t
      fin_cases t <;> decide
    · intro t t' h
      change t.val + taskLength ([1, 1, 1], 1, [(0, 1), (1, 2), (0, 2)], 3) t ≤ t'.val
      rw [hlen]
      simp [Prec] at h
      omega

/-- A chain of four unit tasks needs four time slots, so it misses the deadline `3`. -/
example : precedenceConstrainedSchedulingDeadlineThreeDec
    (bitEncode (([1, 1, 1, 1], 4, [(0, 1), (1, 2), (2, 3)], 3) :
      PrecedenceConstrainedSchedulingInstance)) = false := by
  classical
  rw [precedenceConstrainedSchedulingDeadlineThreeDec, bitDecode_bitEncode]
  apply decide_eq_false
  rintro ⟨_, σ, _, hdeadline, hprec⟩
  have hlen (t : Fin 4) :
      taskLength ([1, 1, 1, 1], 4, [(0, 1), (1, 2), (2, 3)], 3) t = 1 := by
    fin_cases t <;> rfl
  have h01 := hprec 0 1 (by simp [Prec])
  have h12 := hprec 1 2 (by simp [Prec])
  have h23 := hprec 2 3 (by simp [Prec])
  have hd := hdeadline 3
  rw [hlen] at h01 h12 h23 hd
  change σ 3 + 1 ≤ 3 at hd
  omega

/-- A feasible instance with deadline `2` is not an instance of the deadline-`3` problem. -/
example : precedenceConstrainedSchedulingDeadlineThreeDec
    (bitEncode (([1, 1], 1, [(0, 1)], 2) : PrecedenceConstrainedSchedulingInstance)) = false := by
  classical
  simp [precedenceConstrainedSchedulingDeadlineThreeDec,
    MetaMathlibExt.Complexity.NPComplete.PrecedenceConstrainedSchedulingDeadlineThree.WellFormed]

/-- A reflexive precedence pair is not a strict order. -/
example : precedenceConstrainedSchedulingDeadlineThreeDec
    (bitEncode (([1, 1], 2, [(0, 0)], 3) : PrecedenceConstrainedSchedulingInstance)) = false := by
  classical
  rw [precedenceConstrainedSchedulingDeadlineThreeDec, bitDecode_bitEncode]
  apply decide_eq_false
  rintro ⟨⟨hwell, _⟩, _⟩
  have hirr := hwell.2.2.2.1.irrefl (⟨0, by decide⟩ : Fin 2)
  exact hirr (by simp [Prec])
