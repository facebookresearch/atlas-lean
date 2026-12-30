/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Crypto.SymmetricKey.EvenMansour
public import CSLibExt.Crypto.SymmetricKey.Modes
public import Mathlib.Data.Fin.VecNotation

/-!
# Tests for the Even–Mansour cipher
-/

@[expose] public section

namespace Cslib.Crypto.EvenMansourTests

open Cslib.Crypto.EvenMansour

/-- The permutation of the 2-bit blocks that exchanges `00` and `10`. -/
def swapPerm : Equiv.Perm (Fin 2 → Bool) := Equiv.swap ![false, false] ![true, false]

/-- Encryption: `10 ⊕ 10 = 00`, which `swapPerm` sends to `10`, and `10 ⊕ 01 = 11`. -/
example : evenMansour swapPerm (![true, false], ![false, true]) ![true, false] =
    ![true, true] := by
  decide

/-- Decryption recovers the block from the output above. -/
example : (evenMansour swapPerm (![true, false], ![false, true])).symm ![true, true] =
    ![true, false] := by
  decide

/-- The order of the two keys matters: exchanging them changes the output above. -/
example : evenMansour swapPerm (![false, true], ![true, false]) ![true, false] =
    ![false, true] := by
  decide

/-- The single-key variant is the cipher at a pair of equal keys. -/
example : evenMansourSingleKey swapPerm ![true, false] ![true, false] =
    evenMansour swapPerm (![true, false], ![true, false]) ![true, false] :=
  rfl

/-- Decryption undoes encryption, for every permutation, key and block. -/
example {n : ℕ} (P : Equiv.Perm (Fin n → Bool)) (k : (Fin n → Bool) × (Fin n → Bool))
    (x : Fin n → Bool) : (evenMansour P k).symm (evenMansour P k x) = x :=
  Equiv.symm_apply_apply _ x

/-- With the all-zero keys the cipher is the public permutation. -/
example {n : ℕ} (P : Equiv.Perm (Fin n → Bool)) :
    evenMansour P (fun _ => false, fun _ => false) = P := by
  ext x i
  simp

/-- With the identity permutation, the single-key cipher is the identity. -/
example {n : ℕ} (k : Fin n → Bool) : evenMansourSingleKey 1 k = 1 := by
  ext x i
  simp

/-- The cipher is a block cipher in the sense of `Cslib.Crypto.Modes.BlockCipher`. -/
example {n : ℕ} (P : Equiv.Perm (Fin n → Bool)) :
    Cslib.Crypto.Modes.BlockCipher ((Fin n → Bool) × (Fin n → Bool)) (Fin n → Bool) :=
  evenMansour P

end Cslib.Crypto.EvenMansourTests
