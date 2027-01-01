/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Complexity.NPComplete.IntervalGraphSandwich
import CSLibExt.Complexity.NPComplete.IntervalGraphSandwichMemNP
import CSLibExt.Computability.Complexity.Basic
import CSLibExt.Computability.Complexity.CookLevin.BinaryHardness
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith

/-!
# SAT reduces to INTERVAL GRAPH SANDWICH: tests

INTERVAL GRAPH SANDWICH is NP-complete, and the reduction separates satisfiable formulas from
unsatisfiable ones and from bit strings that encode no formula. The problem itself accepts a cycle
of length four with an optional chord and rejects it without the chord.
-/

namespace CSLibExtTest.Complexity.NPComplete.IntervalGraphSandwich

open Cslib.CookLevin Cslib.Complexity Cslib.Logic.LegacyPL
open MetaMathlibExt.BitstringEncoding
open MetaMathlibExt.Complexity.NPComplete.IntervalGraphSandwich

example : NPComplete intervalGraphSandwichDec :=
  NPComplete.mk intervalGraphSandwich_mem_NP
    (NPHard.of_polyManyOneRed Cslib.Complexity.CookLevin.Hardness.satDec_npHard
      satDec_polyManyOneRed_intervalGraphSandwich)

-- The empty formula is satisfiable. A formula with an empty clause is not, and the empty bit string
-- encodes no formula.
example : ∃ f : List Bool → List Bool, IsPolyTime f ∧
    intervalGraphSandwichDec (f (encodeCNF [])) = true ∧
    intervalGraphSandwichDec (f (encodeCNF [[]])) = false ∧
    intervalGraphSandwichDec (f []) = false := by
  obtain ⟨f, hf, he⟩ := satDec_polyManyOneRed_intervalGraphSandwich
  refine ⟨f, hf, ?_⟩
  rw [← he, ← he, ← he]
  have invalid (φ : CNF) : encodeCNF φ ≠ [] := by simp [encodeCNF]
  simp [satDec, SATLang, IsSATEncoded, encodeCNF_injective.eq_iff, CNFSat, invalid]

-- A clause that repeats one literal is satisfiable. Two unit clauses of opposite polarity are not.
example : ∃ f : List Bool → List Bool, IsPolyTime f ∧
    intervalGraphSandwichDec (f (encodeCNF [[(0, false), (0, false), (0, false)]])) = true ∧
    intervalGraphSandwichDec (f (encodeCNF [[(0, false)], [(0, true)]])) = false := by
  obtain ⟨f, hf, he⟩ := satDec_polyManyOneRed_intervalGraphSandwich
  refine ⟨f, hf, ?_⟩
  rw [← he, ← he]
  have yes : CNFSat [[(0, false), (0, false), (0, false)]] := ⟨fun _ => false, by simp⟩
  have no : ¬ CNFSat [[(0, false)], [(0, true)]] := by simp [CNFSat]
  simp [satDec, SATLang, IsSATEncoded, encodeCNF_injective.eq_iff, yes, no]

-- The cycle `0, 1, 2, 3` with the optional chord `{0, 2}`. The intervals of `0` and `2` are
-- `[0, 1]`, and those of `1` and `3` are the endpoints `[0, 0]` and `[1, 1]`.
example : intervalGraphSandwichDec (bitEncode ((4, [(0, 1), (1, 2), (2, 3), (3, 0)],
    [(0, 1), (1, 2), (2, 3), (3, 0), (0, 2)]) : IntervalGraphSandwichInstance)) = true := by
  simp only [intervalGraphSandwichDec, bitDecode_bitEncode, decide_eq_true_eq]
  refine ⟨by unfold WellFormed; decide, _, fun u v h => ?_, le_rfl,
    ![0, 0, 0, 1], ![1, 0, 1, 1], fun v => ?_, fun u v huv => ?_⟩
  · refine ⟨h.1, h.2.imp (fun h => ?_) fun h => ?_⟩ <;>
      exact List.mem_append_left [(0, 2)] h
  · fin_cases v <;> simp
  · fin_cases u <;> fin_cases v <;>
      simp [Upper, Cslib.Complexity.Karp.edgeGraph] at huv ⊢

-- Without the chord, `0` and `2` are disjoint and so are `1` and `3`. A cycle of length four is not
-- an interval graph.
example : intervalGraphSandwichDec (bitEncode ((4, [(0, 1), (1, 2), (2, 3), (3, 0)],
    [(0, 1), (1, 2), (2, 3), (3, 0)]) : IntervalGraphSandwichInstance)) = false := by
  simp only [intervalGraphSandwichDec, bitDecode_bitEncode, decide_eq_false_iff_not]
  rintro ⟨-, H, hlo, hhi, l, r, hlr, h⟩
  have meet (u v : Fin 4) (huv : u ≠ v)
      (he : (u.val, v.val) ∈ [(0, 1), (1, 2), (2, 3), (3, 0)]) : l u ≤ r v ∧ l v ≤ r u := by
    obtain ⟨x, hu, hv⟩ := (h u v huv).mp (hlo ⟨huv, .inl he⟩)
    exact ⟨hu.1.trans hv.2, hv.1.trans hu.2⟩
  have part (u v : Fin 4) (huv : u ≠ v)
      (he : (u.val, v.val) ∉ [(0, 1), (1, 2), (2, 3), (3, 0)] ∧
        (v.val, u.val) ∉ [(0, 1), (1, 2), (2, 3), (3, 0)]) : r u < l v ∨ r v < l u := by
    by_contra! hc
    exact (hhi ((h u v huv).mpr ⟨max (l u) (l v), ⟨le_max_left _ _, max_le (hlr u) hc.1⟩,
      le_max_right _ _, max_le hc.2 (hlr v)⟩)).2.elim he.1 he.2
  have h₀₁ := meet 0 1 (by decide) (by decide)
  have h₁₂ := meet 1 2 (by decide) (by decide)
  have h₂₃ := meet 2 3 (by decide) (by decide)
  have h₃₀ := meet 3 0 (by decide) (by decide)
  rcases part 0 2 (by decide) (by decide) with h₀ | h₀ <;>
    rcases part 1 3 (by decide) (by decide) with h₁ | h₁ <;> linarith

end CSLibExtTest.Complexity.NPComplete.IntervalGraphSandwich
