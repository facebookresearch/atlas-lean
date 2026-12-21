/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Crypto.PublicKey.Lattice.GadgetMatrix
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Tactic.FinCases

namespace Cslib.Crypto.PublicKey.Lattice.Tests

open scoped Matrix

local notation "u₈" => (![5, 6] : Fin 2 → ZMod 8)
local notation "G₈" => (Matrix.of fun (i : Fin 2) (p : Fin 2 × Fin 3) ↦
  (![![![1, 2, 4], ![0, 0, 0]], ![![0, 0, 0], ![1, 2, 4]]] :
    Fin 2 → Fin 2 → Fin 3 → ZMod 8) i (Prod.fst p) (Prod.snd p))
local notation "d₈" => (fun (p : Fin 2 × Fin 3) ↦
  (![![1, 0, 1], ![0, 1, 1]] : Fin 2 → Fin 3 → ZMod 8) (Prod.fst p) (Prod.snd p))
local notation "U₈" => (!![5, 1; 6, 7] : Matrix (Fin 2) (Fin 2) (ZMod 8))
local notation "D₈" => (Matrix.of fun (p : Fin 2 × Fin 3) (j : Fin 2) ↦
  (![![![1, 0, 1], ![0, 1, 1]], ![![1, 0, 0], ![1, 1, 1]]] :
    Fin 2 → Fin 2 → Fin 3 → ZMod 8) j (Prod.fst p) (Prod.snd p))

-- Expected entries are explicit: weights 1, 2, 4, repeated on the diagonal only.
example (j : Fin 3) : (gadgetVector 3 j).val = (![1, 2, 4] : Fin 3 → ℕ) j := by
  rw [val_gadgetVector]
  fin_cases j <;> decide

private theorem gadget_matrix_entries : gadgetMatrix 2 3 = G₈ := by
  apply Matrix.ext
  rintro i ⟨k, j⟩
  rw [gadgetMatrix_apply]
  fin_cases i <;> fin_cases k <;> fin_cases j <;> decide

-- Five is 1 + 4 and six is 2 + 4. Coordinates are read low bit first, by block.
private theorem bit_entries : bitDecomp (w := 3) u₈ = d₈ := by
  funext p
  rcases p with ⟨i, j⟩
  rw [bitDecomp_apply]
  fin_cases i <;> fin_cases j <;> decide

-- The second column has one (1, 0, 0) and seven (1, 1, 1).
private theorem column_bit_entries :
    Matrix.of (fun p j ↦ bitDecomp (w := 3) (Matrix.col U₈ j) p) = D₈ := by
  apply Matrix.ext
  rintro ⟨i, k⟩ j
  rw [Matrix.of_apply, bitDecomp_apply]
  fin_cases i <;> fin_cases k <;> fin_cases j <;> decide

-- Compute both products using the explicit entries, without the reconstruction theorems.
example : gadgetMatrix 2 3 *ᵥ bitDecomp (w := 3) u₈ = u₈ := by
  rw [gadget_matrix_entries, bit_entries]
  funext i
  fin_cases i <;> decide

example : gadgetMatrix 2 3 * Matrix.of (fun p j ↦ bitDecomp (w := 3) (Matrix.col U₈ j) p) = U₈ := by
  rw [gadget_matrix_entries, column_bit_entries]
  apply Matrix.ext
  intro i j
  fin_cases i <;> fin_cases j <;> decide

-- Row products reduce modulo eight, in particular 6 · 4 is zero.
example : u₈ ᵥ* gadgetMatrix 2 3 = fun p ↦
    (![![5, 2, 4], ![6, 4, 0]] : Fin 2 → Fin 3 → ZMod 8) p.1 p.2 := by
  rw [gadget_matrix_entries]
  funext p
  rcases p with ⟨i, j⟩
  fin_cases i <;> fin_cases j <;> decide

-- Zero width has no columns, and modulo one the empty sum is the only residue.
example (j : Fin 1 × Fin 0) : gadgetMatrix 1 0 0 j = 0 := Fin.elim0 j.2

example (u : Fin 1 → ZMod 1) : gadgetMatrix 1 0 *ᵥ bitDecomp (w := 0) u = u := by
  funext i
  exact Subsingleton.elim (α := ZMod 1) _ _

-- Zero blocks have no rows or bit coordinates, even with positive width.
example (u : Fin 0 → ZMod 8) : gadgetMatrix 0 3 *ᵥ bitDecomp (w := 3) u = u := by
  funext i
  exact Fin.elim0 i

-- Clients use all three multiplication theorems through the public API.
example : gadgetMatrix 2 3 *ᵥ bitDecomp (w := 3) u₈ = u₈ :=
  gadgetMatrix_mulVec_bitDecomp (ℓ := 2) (w := 3) u₈

example : gadgetMatrix 2 3 * Matrix.of (fun p j ↦ bitDecomp (w := 3) (Matrix.col U₈ j) p) = U₈ :=
  gadgetMatrix_mul_bitDecomp (ℓ := 2) (w := 3) U₈

example : (u₈ ᵥ* gadgetMatrix 2 3) (1, 2) = 0 :=
  (vecMul_gadgetMatrix (w := 3) u₈ 1 2).trans (by decide)

end Cslib.Crypto.PublicKey.Lattice.Tests
