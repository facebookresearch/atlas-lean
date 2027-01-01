/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Crypto.PublicKey.Lattice.RegevCryptosystem

/-! Examples and checks for `CSLibExt.Crypto.PublicKey.Lattice.RegevCryptosystem`. -/

namespace CSLibExtTest.Crypto.PublicKey.Lattice.RegevCryptosystem

open Cslib.Crypto.PublicKey.Lattice

/-- In $\mathbb{Z}_5$, where $\lfloor 5/2 \rfloor = 2$, the distances from `0` of `0`, `1`, `2`,
`3` and `4` are `0`, `1`, `2`, `2` and `1`. -/
example : ((ZMod.valMinAbs (0 : ZMod 5)).natAbs, (ZMod.valMinAbs (1 : ZMod 5)).natAbs,
    (ZMod.valMinAbs (2 : ZMod 5)).natAbs, (ZMod.valMinAbs (3 : ZMod 5)).natAbs,
    (ZMod.valMinAbs (4 : ZMod 5)).natAbs) = (0, 1, 2, 2, 1) := by
  decide

/-- In $\mathbb{Z}_5$, the values `0` and `4` decrypt to `false` (closer to `0` than to `2`), and
`1`, `2` and `3` to `true`; `1` is as close to `0` as to `2`, and a tie decrypts to `true`. -/
example : (regevDecode (0 : ZMod 5), regevDecode (1 : ZMod 5), regevDecode (2 : ZMod 5),
    regevDecode (3 : ZMod 5), regevDecode (4 : ZMod 5)) = (false, true, true, true, false) := by
  simp only [regevDecode_def]
  decide

/-- Decryption in Regev's cryptosystem never fails: for every private key and ciphertext it
returns some bit. -/
example (n m p : ℕ) [NeZero p] (χ : PMF (ZMod p)) (s : Fin n → ZMod p)
    (c : (Fin n → ZMod p) × ZMod p) : ((regevScheme n m p χ).dec s c).isSome := by
  rw [regevScheme_dec]
  rfl

end CSLibExtTest.Crypto.PublicKey.Lattice.RegevCryptosystem
