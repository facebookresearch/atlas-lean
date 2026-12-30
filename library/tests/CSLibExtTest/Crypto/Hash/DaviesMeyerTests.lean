/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import all CSLibExt.Crypto.Hash.DaviesMeyer

/-! # Tests for the Davies–Meyer compression function -/

namespace Cslib.Crypto.Hash.DaviesMeyerTests

open Cslib.Crypto.Hash Cslib.Crypto.Modes

/- The compression function adds the chaining value to its encryption. -/
example {K X : Type*} [AddGroup X] (E : BlockCipher K X) (k : K) (x : X) :
    daviesMeyer E k x = E k x + x :=
  rfl

/- A toy cipher on `ZMod 4`: the key `k` adds `k`. -/
private def shift : BlockCipher (ZMod 4) (ZMod 4) := fun k => Equiv.addRight k

/- With key `1`, the chaining value `2` becomes `(2 + 1) + 2 = 1`. -/
example : daviesMeyer shift 1 2 = 1 := by
  decide

/- On bit strings under XOR, the identity cipher gives the all-zero output. -/
example (x : Fin 3 → ZMod 2) :
    daviesMeyer (fun _ : Unit => Equiv.refl (Fin 3 → ZMod 2)) () x = 0 := by
  funext i
  simp [daviesMeyer, ← two_mul, show (2 : ZMod 2) = 0 from rfl]

end Cslib.Crypto.Hash.DaviesMeyerTests
