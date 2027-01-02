/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

import CSLibExt.Complexity.NPComplete.PartitionIntoTrianglesPlanarHardness

open MetaMathlibExt.Complexity.NPComplete.PartitionIntoTrianglesPlanar
open MetaMathlibExt.BitstringEncoding

/-- A single polynomial-time map works on every word, even if decoding fails. -/
example : ∃ f : List Bool → List Bool, MetaMathlibExt.ComplexityTheory.IsPolyTime f ∧
    ∀ w, Cslib.CookLevin.satDec w = partitionIntoTrianglesPlanarDec (f w) :=
  satDec_polyManyOneRed_partitionIntoTrianglesPlanar

/-- The empty instance has the empty triangle partition. -/
example : partitionIntoTrianglesPlanarDec (bitEncode (0, ([] : List (ℕ × ℕ)))) = true := by
  classical
  simp only [partitionIntoTrianglesPlanarDec, bitDecode_bitEncode, decide_eq_true_eq]
  exact ⟨⟨⟨by simp, by simp⟩, Or.inl (by simp), dvd_zero _⟩, [], by simp, by simp, by simp⟩

/-- A graph consisting of one isolated vertex is a no-instance. -/
example : partitionIntoTrianglesPlanarDec (bitEncode (1, ([] : List (ℕ × ℕ)))) = false := by
  classical
  simp only [partitionIntoTrianglesPlanarDec, bitDecode_bitEncode, decide_eq_false_iff_not]
  exact fun h => (by decide : ¬ 3 ∣ 1) h.1.2.2
