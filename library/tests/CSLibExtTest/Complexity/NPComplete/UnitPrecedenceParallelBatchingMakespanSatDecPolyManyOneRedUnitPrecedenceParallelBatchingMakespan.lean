/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Complexity.NPComplete.UnitPrecedenceParallelBatchingMakespanSatDecPolyManyOneRedUnitPrecedenceParallelBatchingMakespan
import Mathlib.Tactic.FinCases

/-!
# Tests for SAT reducing to unit precedence-constrained parallel batching

The reduction must be polynomial-time, accept a satisfiable formula, and reject both a
contradictory formula and an undecodable string. Concrete batching tests exercise a precedence
chain, a batch capacity that is not below the number of jobs, invalid lengths, a reflexive
precedence constraint, and insufficient capacity.
-/

open MetaMathlibExt.BitstringEncoding
open MetaMathlibExt.Complexity.NPComplete.PrecedenceConstrainedScheduling
open MetaMathlibExt.Complexity.NPComplete.UnitPrecedenceParallelBatchingMakespan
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
      unitPrecedenceParallelBatchingMakespanDec
        (reduce (encodeCNF [[(0, true)], [(1, false)]])) = true ∧
      unitPrecedenceParallelBatchingMakespanDec
        (reduce (encodeCNF [[(0, true)], [(0, false)]])) = false ∧
      unitPrecedenceParallelBatchingMakespanDec (reduce []) = false := by
  obtain ⟨reduce, hpoly, hcorrect⟩ :=
    satDec_polyManyOneRed_unitPrecedenceParallelBatchingMakespan
  exact ⟨reduce, hpoly, (hcorrect _).symm.trans positive_sat,
    (hcorrect _).symm.trans negative_sat, (hcorrect _).symm.trans malformed_sat⟩

example : unitPrecedenceParallelBatchingMakespanDec
    (bitEncode (([1, 1], 1, [(0, 1)], 2) : PrecedenceConstrainedSchedulingInstance)) = true := by
  classical
  rw [unitPrecedenceParallelBatchingMakespanDec, bitDecode_bitEncode]
  apply decide_eq_true
  constructor
  · refine ⟨⟨by simp, by decide, by simp, ?_, by decide⟩, by decide⟩
    refine { irrefl := ?_, trans := ?_ }
    · intro t h
      simp [Prec] at h
      omega
    · intro a b c hab hbc
      simp [Prec] at hab hbc
      omega
  · refine ⟨fun t => t.val, ?_, ?_, ?_⟩
    · intro u
      have hrun : running ([1, 1], 1, [(0, 1)], 2) (fun t => t.val) u =
          Finset.univ.filter (fun t => t.val = u) := by
        ext t
        simp only [running, Finset.mem_filter, Finset.mem_univ, true_and]
        have ht : taskLength ([1, 1], 1, [(0, 1)], 2) t = 1 := by
          fin_cases t <;> rfl
        rw [ht]
        omega
      rw [hrun]
      apply Finset.card_le_one.mpr
      intro a ha b hb
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ha hb
      exact Fin.ext (ha.trans hb.symm)
    · intro t
      fin_cases t <;> decide
    · intro t t' h
      simp [Prec] at h
      rcases h with ⟨ht, ht'⟩
      have hlen : taskLength ([1, 1], 1, [(0, 1)], 2) t = 1 := by
        fin_cases t <;> rfl
      change t.val + taskLength ([1, 1], 1, [(0, 1)], 2) t ≤ t'.val
      rw [hlen]
      simp [ht, ht']

example : unitPrecedenceParallelBatchingMakespanDec
    (bitEncode (([2, 1], 2, [], 3) : PrecedenceConstrainedSchedulingInstance)) = false := by
  classical
  simp [unitPrecedenceParallelBatchingMakespanDec,
    MetaMathlibExt.Complexity.NPComplete.UnitPrecedenceParallelBatchingMakespan.WellFormed,
    MetaMathlibExt.Complexity.NPComplete.PrecedenceConstrainedScheduling.WellFormed]

example : unitPrecedenceParallelBatchingMakespanDec
    (bitEncode (([1, 1], 2, [(0, 0)], 2) : PrecedenceConstrainedSchedulingInstance)) = false := by
  classical
  rw [unitPrecedenceParallelBatchingMakespanDec, bitDecode_bitEncode]
  apply decide_eq_false
  rintro ⟨hwell, _⟩
  have hirr := hwell.1.2.2.2.1.irrefl (⟨0, by decide⟩ : Fin 2)
  exact hirr (by simp [Prec])

example : unitPrecedenceParallelBatchingMakespanDec
    (bitEncode (([1, 1], 1, [], 1) : PrecedenceConstrainedSchedulingInstance)) = false := by
  classical
  rw [unitPrecedenceParallelBatchingMakespanDec, bitDecode_bitEncode]
  apply decide_eq_false
  rintro ⟨_, σ, hcap, hdeadline, _⟩
  have hzero (t : Fin 2) : σ t = 0 := by
    have hd := hdeadline t
    have hl : taskLength ([1, 1], 1, [], 1) t = 1 := by
      fin_cases t <;> rfl
    rw [hl] at hd
    change σ t + 1 ≤ 1 at hd
    omega
  have hr : running ([1, 1], 1, [], 1) σ 0 = Finset.univ := by
    ext t
    have hl : taskLength ([1, 1], 1, [], 1) t = 1 := by
      fin_cases t <;> rfl
    simp [running, hzero t, hl]
  have hc := hcap 0
  rw [hr] at hc
  simp at hc

/-- Two independent unit jobs fit in one batch of capacity `2`, but `b = 2` is not below the
number of jobs, so the instance is rejected. -/
example : unitPrecedenceParallelBatchingMakespanDec
    (bitEncode (([1, 1], 2, [], 1) : PrecedenceConstrainedSchedulingInstance)) = false := by
  classical
  rw [unitPrecedenceParallelBatchingMakespanDec, bitDecode_bitEncode]
  apply decide_eq_false
  rintro ⟨⟨_, hb⟩, _⟩
  simp at hb
