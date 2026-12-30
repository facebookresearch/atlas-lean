/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import all CSLibExt.Crypto.SymmetricKey.OneBlockPRFCipher

/-! # Tests for the one-block PRF cipher and the bit-flip attack -/

namespace Cslib.Crypto.OneBlockPRFCipherTests

open Cslib.Crypto.Framework Cslib.Crypto.Framework.Migration Cslib.Crypto.PRF

/- A toy keyed function on `2`-bit strings with one-bit keys: the key `true` adds `11`. -/
private def toyF (k : Bool) (r : Fin 2 → ZMod 2) : Fin 2 → ZMod 2 := if k then r + 1 else r

/- The bit-flip attack makes one query and wins the CCA experiment of the toy cipher with
probability `1`. -/
example : (oneBlockFlipAdversary 2 (PMF.pure ())).QueryBounded 1 :=
  queryBounded_oneBlockFlipAdversary 2 _

example : ccaGame (prfEnc toyF) (oneBlockFlipAdversary 2 (PMF.pure ())) = PMF.pure true :=
  ccaGame_oneBlockFlipAdversary toyF (by decide) _

/- With `1`-bit blocks the attack still wins: flipping the only bit of the body. -/
example : ccaGame (prfEnc fun (_ : Unit) (r : Fin 1 → ZMod 2) => r)
    (oneBlockFlipAdversary 1 (PMF.pure true)) = PMF.pure true :=
  ccaGame_oneBlockFlipAdversary _ (by decide) _

/- The query of the attack: the challenge ciphertext of `1` under the key `true` with the IV `01`,
with the first bit of its body flipped, decrypts to `1` with its first bit flipped, `01`. -/
example : (prfEnc toyF).dec true
    ((encrypt (toyF true) 1 ![0, 1]).1, (encrypt (toyF true) 1 ![0, 1]).2 + ![1, 0]) =
      some ![0, 1] := by
  decide

/- The encoding of the bridge: the first-bit string is Katz and Yung's mask `flipFirst`, and a
ciphertext `(r, c)` is the bit string `r ‖ c`. -/
example : bits (fun i : Fin 3 => if (i : ℕ) = 0 then 1 else 0) = Modes.flipFirst 3 := by
  decide

example : code ((![1, 0], ![0, 1]) : (Fin 2 → ZMod 2) × (Fin 2 → ZMod 2)) =
    [true, false, false, true] := by
  decide

end Cslib.Crypto.OneBlockPRFCipherTests
