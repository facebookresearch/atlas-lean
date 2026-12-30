/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import all CSLibExt.Crypto.SymmetricKey.ECB

/-! # Tests for electronic codebook mode -/

namespace Cslib.Crypto.ECBTests

open Cslib.Crypto.Framework Cslib.Crypto.Modes

/- Encryption is deterministic: it is the point mass at the blockwise encryption. -/
example {K X : Type*} [Fintype K] [Nonempty K] (E : BlockCipher K X) (k : K) (m : List X) :
    (ecbScheme E).enc k m = PMF.pure (m.map (E k)) :=
  rfl

/- Decryption inverts encryption, for every block cipher. -/
example {K X : Type*} [Fintype K] [Nonempty K] (E : BlockCipher K X) : (ecbScheme E).Correct := by
  intro k _ m c hc
  rw [show (ecbScheme E).enc k m = PMF.pure (m.map (E k)) from rfl, PMF.mem_support_pure_iff] at hc
  subst hc
  simp [ecbScheme, List.map_map]

/- A toy block cipher on two-bit blocks with one-bit keys: the key `true` complements both bits,
the key `false` is the identity. -/
private def flipBits : Equiv.Perm (Fin 2 → Bool) where
  toFun x i := !x i
  invFun x i := !x i
  left_inv x := by funext i; simp
  right_inv x := by funext i; simp

private def toy : BlockCipher Bool (Fin 2 → Bool) := fun k => if k then flipBits else Equiv.refl _

/- The two blocks `10` and `00` encrypt under the key `true` to `01` and `11`, block by block. -/
example : (ecbScheme toy).enc true [![true, false], ![false, false]] =
    PMF.pure [![false, true], ![true, true]] := by
  change PMF.pure ([![true, false], ![false, false]].map (toy true)) = _
  congr 1
  decide

/- Equal plaintext blocks give equal ciphertext blocks: repeating a block repeats its encryption. -/
example (k : Bool) (x : Fin 2 → Bool) :
    (ecbScheme toy).enc k [x, x] = PMF.pure [toy k x, toy k x] :=
  rfl

/- Decryption of the ciphertext above recovers the message, and never fails. -/
example : (ecbScheme toy).dec true [![false, true], ![true, true]] =
    some [![true, false], ![false, false]] := by
  decide

end Cslib.Crypto.ECBTests
