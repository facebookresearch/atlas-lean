/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import all CSLibExt.Complexity.NPComplete.GraphGrundyNumberingHardness

open Cslib.CookLevin
open MetaMathlibExt.BitstringEncoding (bitDecode bitEncode delimit)
open MetaMathlibExt.Complexity.NPComplete.GraphGrundyNumbering

-- A single source arc uses two proxy vertices and a shared, fixed-colour arc.
example : bitDecode (α := GraphGrundyNumberingInstance)
    (reduce (bitEncode ((2, [(0, 1)]) : GraphGrundyNumberingInstance))) =
    some (6, [(1, 0), (4, 3), (3, 2), (3, 1), (2, 5)]) := by decide

example : reduce [true] = [] := by decide

example : reduce (bitEncode ((2, [(0, 0), (0, 1)]) : GraphGrundyNumberingInstance)) = [] :=
  by decide

example : reduce (bitEncode ((2, [(0, 2)]) : GraphGrundyNumberingInstance)) = [] := by decide

-- `[false]` is a noncanonical payload for the natural number 2.
private def duplicateArcs : List Bool :=
  delimit (bitEncode (3 : ℕ)) ++
    delimit (bitEncode ((0, 2) : ℕ × ℕ)) ++ delimit (delimit [] ++ [false])

example : bitDecode (α := GraphGrundyNumberingInstance) duplicateArcs =
    some (3, [(0, 2), (0, 2)]) := by decide

example : reduce duplicateArcs = [] := by decide

example : ∃ f : List Bool → List Bool, Cslib.Complexity.IsPolyTime f ∧
    graphGrundyNumberingDec (f (encodeCNF [])) = true ∧
    graphGrundyNumberingDec (f (encodeCNF [[]])) = false ∧
    graphGrundyNumberingDec (f []) = false := by
  obtain ⟨f, hf, h⟩ := satDec_polyManyOneRed_graphGrundyNumbering
  refine ⟨f, hf, ?_⟩
  rw [← h, ← h, ← h]
  have hyes : IsSATEncoded (encodeCNF []) := ⟨[], rfl, fun _ => false, by simp⟩
  have hno : ¬ IsSATEncoded (encodeCNF [[]]) := by
    rintro ⟨φ, he, σ, hσ⟩
    obtain rfl := encodeCNF_injective he
    simpa using hσ [] (by simp)
  have hbad : ¬ IsSATEncoded [] := by
    rintro ⟨φ, hφ, _⟩
    have hd := decodeCNF_encodeCNF φ
    rw [hφ, show decodeCNF [] = none from rfl] at hd
    cases hd
  simp [satDec, SATLang, hyes, hno, hbad]
