/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Crypto.SymmetricKey.BlockCipherUniformFamily
import CSLibExt.Crypto.SymmetricKey.RandomizedCBCMode

/-! # Tests for randomized CBC mode on bit strings -/

open Cslib.Crypto.Modes

-- The two-bit block with value `n mod 4`, low bit first.
private def w (n : ℕ) : Fin 2 → Bool := fun i => n.testBit i

-- A toy block cipher on two-bit blocks: the key `true` adds one modulo 4, `false` does nothing.
private def toy (k : Bool) : Equiv.Perm (Fin 2 → Bool) :=
  if k then
    { toFun x := ![!x 0, x 1 ^^ x 0]
      invFun y := ![!y 0, y 1 ^^ !y 0]
      left_inv := by decide
      right_inv := by decide }
  else Equiv.refl _

example : (List.range 4).map (fun n => toy true (w n)) = [w 1, w 2, w 3, w 0] := by decide

-- Addition of blocks in `cbcChain` and `cbcUnchain` is XOR here, and so is subtraction.
example {b : ℕ} (x y : Fin b → Bool) : x + y = (fun i => x i ^^ y i) ∧
    x - y = fun i => x i ^^ y i := ⟨rfl, rfl⟩

-- `c₁ = E(1 ⊕ 1) = 1`, `c₂ = E(1 ⊕ 3) = 3` and `c₃ = E(3 ⊕ 2) = 2`. Chaining by addition modulo 4
-- instead of XOR would start with `E(1 + 1) = 3`.
example : cbcXorBlocks (toy true) (w 1) [w 1, w 3, w 2] = [w 1, w 3, w 2] := by decide

example : cbcXorBlocks (toy true) (w 0) [w 1, w 3, w 2] = [w 2, w 2, w 1] := by decide

-- Equal message blocks can have different ciphertext blocks.
example : cbcXorBlocks (toy true) (w 0) [w 1, w 1] = [w 2, w 0] := by decide

-- Decryption uses the inverse permutation, not the forward one.
example : (randomizedCbc toy).dec true (w 0, [w 2, w 2, w 1]) = some [w 1, w 3, w 2] :=
  congrArg some (by decide)

example : cbcXorUnblocks (toy true) (w 0) [w 2, w 2, w 1] ≠ [w 1, w 3, w 2] := by decide

-- A wrong first block changes the first message block and no other.
example : (randomizedCbc toy).dec true (w 3, [w 2, w 2, w 1]) = some [w 2, w 3, w 2] :=
  congrArg some (by decide)

-- One message has different ciphertexts under one key, one for each first block, and the body
-- belongs to its first block.
example : (w 1, [w 1, w 3, w 2]) ∈ ((randomizedCbc toy).enc true [w 1, w 3, w 2]).support ∧
    (w 0, [w 2, w 2, w 1]) ∈ ((randomizedCbc toy).enc true [w 1, w 3, w 2]).support ∧
    (w 0, [w 1, w 3, w 2]) ∉ ((randomizedCbc toy).enc true [w 1, w 3, w 2]).support := by
  simp only [mem_support_randomizedCbc_enc_iff]
  decide

-- The first block is uniform, whatever the key and the message.
example (k : Bool) (m : List (Fin 2 → Bool)) :
    ((randomizedCbc toy).enc k m).map Prod.fst =
      Cslib.Probability.PMF.uniformOfFintype (Fin 2 → Bool) :=
  (PMF.map_comp _ _ _).trans (PMF.map_id _)

-- The empty message has exactly the ciphertexts with no block after the first one.
example (k : Bool) (x : Fin 2 → Bool) (c : List (Fin 2 → Bool)) :
    (x, c) ∈ ((randomizedCbc toy).enc k []).support ↔ c = [] := by
  rw [mem_support_randomizedCbc_enc_iff, cbcXorBlocks_nil]

example : (randomizedCbc toy).Correct := randomizedCbc_correct toy

-- On two-block messages the scheme is `cbcScheme 2`.
example (k : Bool) (x y : Fin 2 → Bool) :
    (randomizedCbc toy).enc k [x, y] =
      ((cbcScheme 2 toy).enc k ![x, y]).map fun c => (c.1, List.ofFn c.2) :=
  randomizedCbc_enc_ofFn toy k ![x, y]

-- The scheme of a family of block ciphers, at each value of the security parameter.
example (κ b : ℕ → ℕ) (F : Cslib.Crypto.BlockCipher.CipherFamily κ b) (n : ℕ) :
    (randomizedCbc (F n)).Correct := randomizedCbc_correct (F n)
