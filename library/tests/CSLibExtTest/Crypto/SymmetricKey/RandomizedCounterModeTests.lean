/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Crypto.SymmetricKey.RandomizedCounterMode

/-! # Tests for randomized bitstring CTR -/

open Cslib.Crypto.Modes

-- A nonconstant toy family; toggling the low bit selects its second key.
private def toy (k : Bool) (x : BitVec 2) : BitVec 2 := if k then x ^^^ 1 else x

-- Starting at 3 uses counters [3, 0, 1], not [0, 1, 2]. At the first block, XOR and
-- addition differ: 1 XOR 3 is 2, while 1 + 3 is 0 modulo 4.
example : ctrXorBlocks (toy false) 3 [1, 1, 1] = [2, 1, 0] := by
  rw [ctrXorBlocks_eq_mapIdx]
  decide

example : (randomizedCtr toy).dec false (3, [2, 1, 0]) = some [1, 1, 1] := by
  change some (ctrXorBlocks (toy false) 3 [2, 1, 0]) = _
  rw [ctrXorBlocks_eq_mapIdx]
  decide

-- Two different transmitted counters can occur for the same key and plaintext. Mixing the
-- prefix of one with the body of the other gives a ciphertext outside this distribution.
example : (3, [2, 1, 0]) ∈ ((randomizedCtr toy).enc false [1, 1, 1]).support ∧
    (0, [1, 0, 3]) ∈ ((randomizedCtr toy).enc false [1, 1, 1]).support ∧
    (0, [2, 1, 0]) ∉ ((randomizedCtr toy).enc false [1, 1, 1]).support := by
  simp only [mem_support_randomizedCtr_enc_iff, ctrXorBlocks_eq_mapIdx]
  decide

-- A longer message revisits the first counter. This also exercises the second key and
-- nonconstant plaintext, without imposing a no-wrap condition for correctness.
example : ctrXorBlocks (toy true) 2 [0, 1, 2, 3, 0] = [3, 3, 3, 3, 3] := by
  rw [ctrXorBlocks_eq_mapIdx]
  decide

-- Even an empty plaintext transmits a counter and decrypts to an empty list.
example : (2, []) ∈ ((randomizedCtr toy).enc true []).support := by
  rw [mem_support_randomizedCtr_enc_iff, ctrXorBlocks_eq_mapIdx]
  rfl

example : (randomizedCtr toy).Correct := randomizedCtr_correct toy
