/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Coding.RegularSyndromeDecoding

/-! # Regression tests for regular words and their syndrome solution sets -/

namespace Cslib.CodingTheory.RegularSyndromeDecodingTests

open Matrix

private def word (a b c d : ZMod 2) (p : Fin 2 × Fin 2) : ZMod 2 :=
  (![![a, b], ![c, d]] : Fin 2 → Fin 2 → ZMod 2) p.1 p.2

-- The diagonally supported word has one bit in each chunk, so weight two.
example : IsRegularWord (word 1 0 0 1) := by
  rw [isRegularWord_iff_hammingNorm_chunks]
  decide

example : hammingNorm (word 1 0 0 1) = 2 := by decide

-- The packed word has the same weight, but the two bits are in its first chunk.
example : hammingNorm (word 1 1 0 0) = 2 := by decide

example : ¬ IsRegularWord (word 1 1 0 0) := by
  rw [isRegularWord_iff_hammingNorm_chunks]
  decide

-- The four concrete position choices have these independently specified entries.
private def expectedWord (p : Fin 2 → Fin 2) : Fin 2 × Fin 2 → ZMod 2 :=
  if p 0 = 0 then
    if p 1 = 0 then word 1 0 1 0 else word 1 0 0 1
  else
    if p 1 = 0 then word 0 1 1 0 else word 0 1 0 1

private theorem regularWordOfPositions_eq_expected (p : Fin 2 → Fin 2) :
    regularWordOfPositions p = expectedWord p := by
  funext c
  rw [regularWordOfPositions_apply]
  revert p c
  decide

example : regularWordOfPositions ![0, 1] = word 1 0 0 1 := by
  rw [regularWordOfPositions_eq_expected]
  decide

-- Independently enumerate the four position choices and all sixteen binary words.
example : Function.Injective (regularWordOfPositions (w := 2) (m := 2)) := by
  change ∀ p q, regularWordOfPositions p = regularWordOfPositions q → p = q
  simp only [regularWordOfPositions_eq_expected]
  decide

example : Set.range (regularWordOfPositions (w := 2) (m := 2)) =
    {word 1 0 1 0, word 1 0 0 1, word 0 1 1 0, word 0 1 0 1} := by
  ext x
  simp only [Set.mem_range, Set.mem_insert_iff, Set.mem_singleton_iff,
    regularWordOfPositions_eq_expected]
  revert x
  decide

-- The row [0, 1 | 0, 1] reads the parity of the second bit of each chunk.
private def parity : Matrix (Fin 1) (Fin 2 × Fin 2) (ZMod 2) :=
  fun _ p ↦ if p.2 = 1 then 1 else 0

private def singleRow (x : Fin 2 × Fin 2 → ZMod 2) : Matrix (Fin 1) (Fin 2 × Fin 2) (ZMod 2) :=
  fun _ ↦ x

-- The span of a single row is contained in the code exactly when that row is a codeword.
private theorem mem_parity_iff_row_mul (x : Fin 2 × Fin 2 → ZMod 2) :
    x ∈ LinearCode.ofParityCheck parity ↔ singleRow x * parityᵀ = 0 := by
  rw [← LinearCode.ofGenerator_le_ofParityCheck_iff]
  constructor
  · intro hx z hz
    apply (Submodule.span_le.mpr ?_) (LinearCode.mem_ofGenerator_iff_mem_span_rows.mp hz)
    rintro _ ⟨_, rfl⟩
    exact hx
  · intro h
    exact h (LinearCode.mem_ofGenerator_iff_mem_span_rows.mpr (Submodule.subset_span ⟨0, rfl⟩))

-- The checked bits are both 0 in 1010 and differ in 1001.
example : word 1 0 1 0 ∈ LinearCode.ofParityCheck parity := by
  rw [mem_parity_iff_row_mul]
  decide

example : word 1 0 0 1 ∉ LinearCode.ofParityCheck parity := by
  rw [mem_parity_iff_row_mul]
  decide

-- The four regular words split into two fibers: matching positions give zero, mixed give one.
example (x : Fin 2 × Fin 2 → ZMod 2) :
    x ∈ regularSyndromeSolutions parity 0 ↔ x = word 1 0 1 0 ∨ x = word 0 1 0 1 := by
  simp only [mem_regularSyndromeSolutions_iff, isRegularWord_iff_hammingNorm_chunks]
  revert x
  decide

example (x : Fin 2 × Fin 2 → ZMod 2) :
    x ∈ regularSyndromeSolutions parity 1 ↔ x = word 1 0 0 1 ∨ x = word 0 1 1 0 := by
  simp only [mem_regularSyndromeSolutions_iff, isRegularWord_iff_hammingNorm_chunks]
  revert x
  decide

-- There are no columns when there are no chunks: the empty word is regular and has syndrome 0.
example (H : Matrix (Fin 1) (Fin 0 × Fin 2) (ZMod 2)) (x : Fin 0 × Fin 2 → ZMod 2) :
    x ∈ regularSyndromeSolutions H 0 := by
  rw [mem_regularSyndromeSolutions_iff, isRegularWord_iff_hammingNorm_chunks]
  exact ⟨fun j ↦ j.elim0, funext fun i ↦ by simp [Matrix.mulVec, dotProduct]⟩

example (H : Matrix (Fin 1) (Fin 0 × Fin 2) (ZMod 2)) (x : Fin 0 × Fin 2 → ZMod 2) :
    x ∉ regularSyndromeSolutions H 1 := by
  rw [mem_regularSyndromeSolutions_iff]
  intro h
  have hh := congrFun h.2 0
  simp [Matrix.mulVec, dotProduct] at hh

-- One empty chunk cannot contain a bit, even for a zero syndrome.
example (H : Matrix (Fin 1) (Fin 1 × Fin 0) (ZMod 2)) (x : Fin 1 × Fin 0 → ZMod 2) :
    x ∉ regularSyndromeSolutions H 0 := by
  rw [mem_regularSyndromeSolutions_iff, isRegularWord_iff_hammingNorm_chunks]
  intro h
  simpa [hammingNorm] using h.1 0

-- A client recovers one position per chunk and the weight from regularity of a solution.
example {x : Fin 2 × Fin 2 → ZMod 2} (hx : x ∈ regularSyndromeSolutions parity 1) :
    hammingNorm x = 2 ∧ ∃ p : Fin 2 → Fin 2, ∀ c : Fin 2 × Fin 2,
      x c = if c.2 = p c.1 then 1 else 0 := by
  have hreg := (mem_regularSyndromeSolutions_iff.mp hx).1
  have hmem : x ∈ {u | IsRegularWord u} := hreg
  obtain ⟨p, _, hp⟩ := bijOn_regularWord_of_positions.surjOn hmem
  exact ⟨hreg.hammingNorm_eq, p, fun c ↦ (congrFun hp c).symm.trans (regularWordOfPositions_apply p c)⟩

-- At zero syndrome, a regular solution can be used directly as a parity-check codeword.
example {x : Fin 2 × Fin 2 → ZMod 2} (hx : x ∈ regularSyndromeSolutions parity 0) :
    x ∈ LinearCode.ofParityCheck parity := by
  rw [regularSyndromeSolutions_zero, Set.mem_ofPred_eq] at hx
  exact hx.2

end Cslib.CodingTheory.RegularSyndromeDecodingTests
