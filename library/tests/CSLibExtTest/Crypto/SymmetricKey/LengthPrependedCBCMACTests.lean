/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Crypto.SymmetricKey.LengthPrependedCBCMAC

/-!
# Tests for `CSLibExt.Crypto.SymmetricKey.LengthPrependedCBCMAC`

* For any keyed function, the scheme's key generation is `gen`, and verification accepts exactly
  the tag of raw CBC-MAC on the length-prepended message.
* On one-bit blocks with the identity as keyed function, the tag of the empty message is the
  length block of `0`, and verification accepts it.
-/

set_option autoImplicit false

namespace Cslib.Crypto.Modes.LengthPrependedCBCMACTests

open Cslib.Crypto.Modes

-- Key generation is `gen`, and verification accepts a tag exactly when it is raw CBC-MAC on the
-- message with its block count prepended.
example (n : ℕ) (K : Type) (gen : PMF K) (F : K → CBCMACBlock n → CBCMACBlock n)
    (encodeLength : Fin (2 ^ n) ↪ CBCMACBlock n) :
    (lengthPrependedCbcMacScheme n K gen F encodeLength).1.gen = gen :=
  (lengthPrependedCbcMacScheme n K gen F encodeLength).2.1

example (n : ℕ) (K : Type) (gen : PMF K) (F : K → CBCMACBlock n → CBCMACBlock n)
    (encodeLength : Fin (2 ^ n) ↪ CBCMACBlock n) (k : K)
    (m : {m : List (CBCMACBlock n) // m.length < 2 ^ n}) (t : CBCMACBlock n) :
    (lengthPrependedCbcMacScheme n K gen F encodeLength).1.verify k m t = true ↔
      cbcMacList (F k) (encodeLength ⟨m.val.length, m.property⟩ :: m.val) = t := by
  rw [(lengthPrependedCbcMacScheme n K gen F encodeLength).2.2.2 k m t, decide_eq_true_iff]

/-- The length block of one-bit blocks: the number of blocks, `0` or `1`, as a bit. -/
private def bitLength : Fin (2 ^ 1) ↪ CBCMACBlock 1 :=
  ⟨fun i _ => (i.val : ZMod 2), by decide⟩

-- With the identity as keyed function, the empty message is tagged with the length block of `0`,
-- the zero block, and verification accepts that tag.
example : (lengthPrependedCbcMacScheme 1 Unit (PMF.pure ()) (fun _ x => x) bitLength).1.tag ()
    ⟨[], by decide⟩ = PMF.pure 0 := by
  rw [(lengthPrependedCbcMacScheme 1 Unit (PMF.pure ()) (fun _ x => x) bitLength).2.2.1]
  congr 1

example : (lengthPrependedCbcMacScheme 1 Unit (PMF.pure ()) (fun _ x => x) bitLength).1.verify ()
    ⟨[], by decide⟩ 0 = true := by
  rw [(lengthPrependedCbcMacScheme 1 Unit (PMF.pure ()) (fun _ x => x) bitLength).2.2.2,
    decide_eq_true_iff]
  funext i
  simp [cbcMacList, bitLength]

end Cslib.Crypto.Modes.LengthPrependedCBCMACTests
