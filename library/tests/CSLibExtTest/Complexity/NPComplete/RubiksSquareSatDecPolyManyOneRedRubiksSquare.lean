/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Computability.Complexity.DenseToBinary
import CSLibExt.Complexity.NPComplete.RubiksSquareSatDecPolyManyOneRedRubiksSquare

/-!
# Tests for the reduction to Rubik's Square

Check the exact move threshold on a two-by-two puzzle and use a single reduction witness on
a satisfiable formula, a contradictory pair of unit clauses and a truncated encoding.
-/

namespace CSLibExtTest.Complexity.NPComplete.RubiksSquareSatDecPolyManyOneRedRubiksSquare

open MetaMathlibExt.Complexity.NPComplete.RubiksSquare
open MetaMathlibExt.BitstringEncoding

private abbrev turnedRow (k : ℕ) : RubiksSquareInstance :=
  (2, [[1, 1], [0, 0]], [[0, 0], [1, 1]], [3, 2], [2, 3], [4, 4], [5, 5], k)

private theorem turnedRow_config (k : ℕ) :
    config (turnedRow k) = flipRow 0 (monoConfig 2 0 1 2 3 4 5) := by
  simp only [config, turnedRow, flipRow, Config.mk.injEq, funext_iff]
  decide

private theorem turnedRow_wellFormed (k : ℕ) : WellFormed (turnedRow k) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
    monoConfig 2 0 1 2 3 4 5, by simp [solvedPlacements], [.inl 0], (turnedRow_config k).symm⟩
  all_goals dsimp only [turnedRow]
  all_goals decide

example : rubiksSquareDec (bitEncode (turnedRow 1)) = true := by
  simp only [rubiksSquareDec, bitDecode_bitEncode, decide_eq_true_eq]
  refine ⟨turnedRow_wellFormed _, [.inl 0], by decide, 0, 1, 2, 3, 4, 5, by decide, ?_⟩
  decide

example : rubiksSquareDec (bitEncode (turnedRow 0)) = false := by
  simp only [rubiksSquareDec, bitDecode_bitEncode, decide_eq_false_iff_not]
  rintro ⟨_, moves, hlen, hs⟩
  have hnil : moves = [] := List.length_eq_zero_iff.mp (Nat.eq_zero_of_le_zero hlen)
  subst moves
  rcases hs with ⟨t, _, _, _, _, _, _, ht, _, _, _, _, _⟩
  have h₀ : (1 : ℕ) = t := ht 0 0
  have h₁ : (0 : ℕ) = t := ht 0 1
  omega

open Cslib.CookLevin Cslib.Complexity.DenseSAT.ToBinary

example : ∃ f : List Bool → List Bool, Cslib.Complexity.IsPolyTime f ∧
    rubiksSquareDec (f (encodeCNF [[(0, true)]])) = true ∧
    rubiksSquareDec (f (encodeCNF [[(0, true)], [(0, false)]])) = false ∧
    rubiksSquareDec (f [true, false]) = false := by
  obtain ⟨f, hpoly, h⟩ := satDec_polyManyOneRed_rubiksSquare
  refine ⟨f, hpoly, ?_, ?_, ?_⟩
  · rw [← h, satDec_encodeCNF]
    refine ⟨fun _ => true, ?_⟩
    intro C hC
    obtain rfl := List.mem_singleton.mp hC
    exact ⟨0, true, by simp, rfl⟩
  · rw [← h, Bool.eq_false_iff, ne_eq, satDec_encodeCNF]
    rintro ⟨v, hv⟩
    obtain ⟨x, b, hm, hb⟩ := hv [(0, true)] (by simp)
    obtain ⟨y, c, hn, hc⟩ := hv [(0, false)] (by simp)
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (List.mem_singleton.mp hm)
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (List.mem_singleton.mp hn)
    cases hb.symm.trans hc
  · rw [← h]
    exact satDec_of_decodeCNF_eq_none rfl

end CSLibExtTest.Complexity.NPComplete.RubiksSquareSatDecPolyManyOneRedRubiksSquare
