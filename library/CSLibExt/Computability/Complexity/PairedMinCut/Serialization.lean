/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Computability.Complexity.PairedMinCut.Rewards
public import CSLibExt.Complexity.NPComplete.PairedMinCutIndependentSetReduction

/-! # Canonical serialization of the Independent Set paired-cut construction -/

@[expose] public section

namespace CSLibExt.Complexity.NPComplete.PairedMinCut.Serialization

open Cslib.Complexity.Karp MetaMathlibExt.BitstringEncoding

/-- The validated instance map equals the framed header, complete reward/gadget stream and bound.
The stream is the actual reverse walk's result, not a separately specified edge oracle. -/
theorem valid_serialization (k n : ℕ) (bits : List Bool)
    (hlen : bits.length = (pairs n).length) (hk : k ≤ n) :
    let found := (pairs n).filter fun e => adjBits n bits e.1 e.2
    let M := n + 1
    let B := M * found.length + (n - k)
    let C := n + 1 + found.length
    independentSetToPairedMinCut (encodeKG k n bits) =
      delimit (Computability.encodeNat C) ++
        (delimit (bitEncode (Rewards.rewards n n) ++
          (Walk.emitPrefix n M (B + 1) n bits.reverse C []).2) ++
            Computability.encodeNat B) := by
  dsimp only
  rw [independentSetToPairedMinCut_valid k n bits hlen hk]
  rw [Encoding.bitEncode_instance_split]
  rw [Encoding.walk_bridge_found n (n + 1)
    ((n + 1) * ((pairs n).filter fun e => adjBits n bits e.1 e.2).length + (n - k) + 1)
    bits [] hlen]
  simp only [List.append_nil, Rewards.rewards]

end CSLibExt.Complexity.NPComplete.PairedMinCut.Serialization
