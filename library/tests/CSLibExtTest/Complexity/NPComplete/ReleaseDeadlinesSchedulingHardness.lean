/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Complexity.NPComplete.ReleaseDeadlinesSchedulingHardness

/-!
# Tests for the SAT reduction to single-machine scheduling with release times and deadlines

Checks concrete scheduling instances matching the separator-job construction (empty, zero-duration,
partitionable, odd-sum, and even-sum non-partitionable cases) and verifies that the reduction
preserves empty, satisfiable, unsatisfiable, and malformed SAT inputs.
-/

namespace CSLibExtTest.Complexity.NPComplete.ReleaseDeadlinesSchedulingHardness

open MetaMathlibExt.Complexity.NPComplete.ReleaseDeadlinesScheduling
open Cslib.CookLevin

/-- Empty PARTITION image: only the unit separator job on `[0, 1)`. -/
example : ReleaseDeadlinesSchedulingFeasible [(1, 0, 1)] :=
  ⟨[0], rfl, by decide, by decide⟩

/-- Zero-duration job alongside the unit separator job. -/
example : ReleaseDeadlinesSchedulingFeasible [(1, 0, 1), (0, 0, 1)] :=
  ⟨[0, 0], rfl, by decide, by decide⟩

/-- Image of `[1, 1]`: two jobs of length `2` split around the separator on `[2, 3)`. -/
example : ReleaseDeadlinesSchedulingFeasible [(1, 2, 3), (2, 0, 5), (2, 0, 5)] :=
  ⟨[2, 0, 3], rfl, by decide, by decide⟩

/-- Image of `[1, 2, 1]`: lengths `2, 4, 2` split as `{2, 2}` before `[4, 5)` and `{4}` after. -/
example : ReleaseDeadlinesSchedulingFeasible [(1, 4, 5), (2, 0, 9), (4, 0, 9), (2, 0, 9)] :=
  ⟨[4, 0, 5, 2], rfl, by decide, by decide⟩

/-- Image of `[1]` (odd total): a job of length `2` cannot fit on either side of `[1, 2)`. -/
example : ¬ ReleaseDeadlinesSchedulingFeasible [(1, 1, 2), (2, 0, 3)] := by
  rintro ⟨st, -, hb, hd⟩
  have h0 := hb 0 (by decide)
  have h1 := hb 1 (by decide)
  have h01 := hd 0 (by decide) 1 (by decide) (by decide)
  simp at h0 h1 h01
  omega

/-- Image of `[3, 1]` (even total `4`, not partitionable): length `6` fits in neither `[0, 4)` nor
`[5, 9)`. -/
example : ¬ ReleaseDeadlinesSchedulingFeasible [(1, 4, 5), (6, 0, 9), (2, 0, 9)] := by
  rintro ⟨st, -, hb, hd⟩
  have h0 := hb 0 (by decide)
  have h1 := hb 1 (by decide)
  have h01 := hd 0 (by decide) 1 (by decide) (by decide)
  simp at h0 h1 h01
  omega

/-- Undecodable bitstrings are rejected. -/
example : releaseDeadlinesSchedulingDec [true] = false := rfl

/-- The reduction preserves empty, satisfiable, unsatisfiable, and malformed SAT inputs. -/
example :
    ∃ f : List Bool → List Bool, Cslib.Complexity.IsPolyTime f ∧
      releaseDeadlinesSchedulingDec (f (encodeCNF [])) = true ∧
      releaseDeadlinesSchedulingDec
        (f (encodeCNF [[(0, true)], [(0, false), (1, true)]])) = true ∧
      releaseDeadlinesSchedulingDec (f (encodeCNF [[(2, true)], [(2, false)]])) = false ∧
      releaseDeadlinesSchedulingDec (f []) = false ∧
      releaseDeadlinesSchedulingDec (f [true]) = false := by
  classical
  obtain ⟨f, hf, hcorrect⟩ := satDec_polyManyOneRed_releaseDeadlinesScheduling
  refine ⟨f, hf, ?_, ?_, ?_, ?_, ?_⟩
  · rw [← hcorrect]
    have hx : encodeCNF [] ∈ SATLang := ⟨[], rfl, ⟨fun _ => false, by simp⟩⟩
    simp only [satDec, ite_eq_left hx]
  · rw [← hcorrect]
    have hsat : CNFSat [[(0, true)], [(0, false), (1, true)]] := by
      refine ⟨fun _ => true, ?_⟩
      intro c hc
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
      rcases hc with rfl | rfl
      · exact ⟨0, true, by simp, rfl⟩
      · exact ⟨1, true, by simp, rfl⟩
    have hx : encodeCNF [[(0, true)], [(0, false), (1, true)]] ∈ SATLang := ⟨_, rfl, hsat⟩
    simp only [satDec, ite_eq_left hx]
  · rw [← hcorrect]
    have hnot : ¬ IsSATEncoded (encodeCNF [[(2, true)], [(2, false)]]) := by
      rintro ⟨φ, he, v, hv⟩
      rw [encodeCNF_injective he] at hv
      obtain ⟨_, _, h1, hv1⟩ := hv [(2, true)] (by simp)
      obtain ⟨_, _, h2, hv2⟩ := hv [(2, false)] (by simp)
      simp only [List.mem_singleton, Prod.mk.injEq] at h1 h2
      rcases h1 with ⟨rfl, rfl⟩
      rcases h2 with ⟨rfl, rfl⟩
      simp_all
    simp [satDec, SATLang, hnot]
  · rw [← hcorrect]
    have hnot : ¬ IsSATEncoded [] := by
      rintro ⟨φ, he, _⟩
      have hd := decodeCNF_encodeCNF φ
      rw [he] at hd
      simp [decodeCNF, decodeCNFAux, readUnaryLength] at hd
    simp [satDec, SATLang, hnot]
  · rw [← hcorrect]
    have hnot : ¬ IsSATEncoded [true] := by
      rintro ⟨φ, he, _⟩
      have hd := decodeCNF_encodeCNF φ
      rw [he] at hd
      simp [decodeCNF, decodeCNFAux, readUnaryLength] at hd
    simp [satDec, SATLang, hnot]

end CSLibExtTest.Complexity.NPComplete.ReleaseDeadlinesSchedulingHardness
