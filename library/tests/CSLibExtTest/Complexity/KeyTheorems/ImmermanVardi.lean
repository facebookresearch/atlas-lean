/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import CSLibExt.Complexity.KeyTheorems.ImmermanVardi

namespace MetaMathlibExt.Complexity.KeyTheorems.ImmermanVardi

open MetaMathlibExt.BitstringEncoding MetaMathlibExt.ComplexityTheory

/-- The main theorem, at its full name and statement. -/
example (K : Set OrderedGraph) :
    ogEncodings K ∈ MetaMathlibExt.ComplexityTheory.P ↔ ogLFPDefinable K :=
  immerman_vardi K

/-- Base-`3` digits `(1, 2)`, least significant first, stand for `1 + 2 * 3 = 7`. -/
example : tupleVal (![1, 2] : Fin 2 → Fin 3) = 7 := by
  decide

/-- The unary layout of a graph with two vertices. -/
example : layout 2 [false, true, false, false] = [true, true, false, false, true, false, false] :=
  rfl

/-- A short edge table is padded with `false` to length `n * n`. -/
example : canonTable (2, [true]) = [true, false, false, false] := by
  decide

/-- A long edge table is cut to length `n * n`. -/
example : canonTable (1, [true, true]) = [true] := by
  decide

/-- The edge table is read row by row: entry `1 * 2 + 0` is the edge from `1` to `0`. -/
example : ogEdge (2, [false, false, true, false]) 1 0 :=
  rfl

example : ¬ ogEdge (2, [false, false, true, false]) 0 1 := by
  simp [ogEdge]

/-- Decoding the canonical encoding of a graph with a table of the right length gives its unary
layout. -/
example : layoutOf (bitEncode ((2, [false, true, false, false]) : ℕ × List Bool)) =
    layout 2 [false, true, false, false] := by
  simp [layoutOf]

/-- A table of the wrong length gives the empty bitstring. -/
example : layoutOf (bitEncode ((2, [false, true]) : ℕ × List Bool)) = [] := by
  simp [layoutOf]

/-- `∃ x ∃ y, E(x, y)` holds in the graph with the single edge `0 → 1`. -/
example : ogLFPSat (2, [false, true, false, false]) (by decide)
    (.exists (.exists (.rel 1 [0, 1]))) := by
  refine ⟨by simp [OGWellFormed], by simp [AllLFPPositive], ?_⟩
  simp only [ogEval.eq_6, ogEval.eq_2]
  exact ⟨1, 0, by simp [ogBase, ogEdge]⟩

/-- `∃ x ∃ y, E(x, y)` fails in the graph with no edges. -/
example : ¬ ogLFPSat (2, [false, false, false, false]) (by decide)
    (.exists (.exists (.rel 1 [0, 1]))) := by
  rintro ⟨-, -, h⟩
  simp only [ogEval.eq_6, ogEval.eq_2] at h
  obtain ⟨a, b, h⟩ := h
  fin_cases a <;> fin_cases b <;> simp [ogBase, ogEdge] at h

/-- Inside a least fixed point, the bound symbol must occur positively. -/
example : ¬ AllLFPPositive (.lfp 2 1 (.not (.rel 2 [0])) [0]) := by
  simp [AllLFPPositive, PositiveIn, NegativeIn]

end MetaMathlibExt.Complexity.KeyTheorems.ImmermanVardi
