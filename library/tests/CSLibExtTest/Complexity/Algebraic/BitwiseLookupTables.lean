/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.Algebraic.BitwiseLookupTables
import Mathlib.Algebra.Field.Rat

/-!
# Tests for bitwise instruction tables

* The table of AND on two words of `W` bits has `2 ^ (2 * W)` entries.
* Entries of the table of AND on two words of two bits.
* A chunked index lists the first word's chunks, then the second word's chunks.
* AND, OR and exclusive OR of bytes from their two nibbles.
* The multilinear extension of the table of AND on two words of two bits.
* One pair of cost constants makes the table of AND decomposable for every chunk width.
-/

namespace Cslib.Complexity.DecomposableLookupTables

example (W : ℕ) : Fintype.card (Fin (W + W) → Bool) = 2 ^ (2 * W) := by
  simp [two_mul]

-- `AND(3, 2) = 2` and `AND(1, 2) = 0`, with the least significant bit of each word first.
example : bitwiseAndTable ℚ 2 ![true, true, false, true] = 2 :=
  congrArg Nat.cast (by decide : (BitVec.ofFnLE ![true, true] &&&
    BitVec.ofFnLE ![false, true]).toNat = 2)

example : bitwiseAndTable ℚ 2 ![true, false, false, true] = 0 :=
  (congrArg Nat.cast (by decide : (BitVec.ofFnLE ![true, false] &&&
    BitVec.ofFnLE ![false, true]).toNat = 0)).trans Nat.cast_zero

-- Chunk 0 holds `x = 1`, `y = 0` and chunk 1 holds `x = 0`, `y = 1`.
example : chunkPairEquiv 2 1 ![![true, false], ![false, true]] = ![true, false, false, true] := by
  decide

example (x y : BitVec (2 * 4)) :
    (x &&& y).toNat = (x.extractLsb' 0 4 &&& y.extractLsb' 0 4).toNat +
      16 * (x.extractLsb' 4 4 &&& y.extractLsb' 4 4).toNat ∧
    (x ||| y).toNat = (x.extractLsb' 0 4 ||| y.extractLsb' 0 4).toNat +
      16 * (x.extractLsb' 4 4 ||| y.extractLsb' 4 4).toNat ∧
    (x ^^^ y).toNat = (x.extractLsb' 0 4 ^^^ y.extractLsb' 0 4).toNat +
      16 * (x.extractLsb' 4 4 ^^^ y.extractLsb' 4 4).toNat := by
  simpa [Fin.sum_univ_two] using ((bitwise_table_decomposition ℚ two_pos 4).1 x y).2

example (a₀ a₁ b₀ b₁ : ℚ) :
    tableMultilinearExt (bitwiseAndTable ℚ 2) ![a₀, a₁, b₀, b₁] = a₀ * b₀ + 2 * (a₁ * b₁) := by
  rw [(bitwise_table_decomposition ℚ one_pos 2).2.2.2.1, Fin.sum_univ_two]
  simp [Fin.natAdd]

example (F : Type*) [Field F] (c : ℕ) (hc : 0 < c) :
    ∃ C D : ℕ, ∀ m : ℕ, IsDecomposableTable F c c C D
      fun r : Fin c → Fin (m + m) → Bool => bitwiseAndTable F (c * m) (chunkPairEquiv c m r) :=
  ⟨2, 0, fun m => (bitwise_table_decomposition F hc m).2.2.1⟩

end Cslib.Complexity.DecomposableLookupTables
