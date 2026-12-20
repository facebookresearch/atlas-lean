/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Crypto.Hash.MerkleDamgardPadding
import MathlibExt.Data.List.ToChunksUniform

/-!
# Little-endian bit packing

Pack a bit list into natural-number octets in least-significant-bit-first order.
The final partial octet is filled with zero bits. Re-expanding the octets
recovers the original bits followed by those zeros.

Adapted from the Lean formalization of septet packing in 3GPP TS 23.038 §6.1.2.1.1.
The fixed-width encoder and decoder are the ones used by Merkle–Damgård padding.
-/

public section

namespace Cslib.Crypto.MerkleDamgardPadding

/-- Re-encoding a decoded bit list at its original width recovers the list. -/
theorem encodeLength_decodeLength (l : List Bool) :
    encodeLength l.length (decodeLength l) = l := by
  simp only [encodeLength, decodeLength]
  have h := Nat.toBitsBE_ofBitsBE l.reverse
  rw [List.length_reverse] at h
  rw [h, List.reverse_reverse]

/-- A little-endian bit list decodes to a number below two to the power of its length. -/
theorem decodeLength_lt (l : List Bool) : decodeLength l < 2 ^ l.length := by
  have h := Nat.ofBitsBE_lt l.reverse
  rwa [List.length_reverse] at h

end Cslib.Crypto.MerkleDamgardPadding

namespace Cslib.Encoding.LittleEndianBitPacking

open Cslib.Crypto.MerkleDamgardPadding
  (encodeLength decodeLength length_encodeLength encodeLength_decodeLength decodeLength_lt)

/-- The number of zero bits to append to reach the next octet boundary, or zero if aligned. -/
@[expose] def octetFill (n : Nat) : Nat := (8 - n % 8) % 8

/-- Pack bits into octets, with the first bit in each group at position zero.
A partial final group is filled with zeros at the more significant positions. -/
@[expose] def packBits (b : List Bool) : List Nat :=
  (List.toChunks 8 (b ++ List.replicate (octetFill b.length) false)).map decodeLength

/-- Every group of the zero-filled input to `packBits` has eight bits. -/
theorem length_mem_packBits_chunks (b : List Bool) :
    ∀ c ∈ List.toChunks 8 (b ++ List.replicate (octetFill b.length) false), c.length = 8 :=
  List.length_eq_of_mem_toChunks_of_dvd (by omega) _ (by
    simp only [List.length_append, List.length_replicate, octetFill]
    exact Nat.dvd_of_mod_eq_zero (by omega))

/-- Packing a bit list of length `n` produces `⌈n/8⌉` octets. -/
theorem length_packBits (b : List Bool) : (packBits b).length = (b.length + 7) / 8 := by
  simp only [packBits, List.length_map]
  rw [List.length_toChunks _ _ (by omega)]
  simp only [List.length_append, List.length_replicate, octetFill]
  omega

/-- Every packed value is below 256. -/
theorem packBits_lt (b : List Bool) : ∀ o ∈ packBits b, o < 256 := by
  intro o ho
  simp only [packBits, List.mem_map] at ho
  obtain ⟨c, hc, rfl⟩ := ho
  have h := decodeLength_lt c
  rw [length_mem_packBits_chunks b c hc] at h
  exact h

/-- Expanding the packed octets recovers the original bit list followed by its zero fill. -/
theorem flatMap_packBits (b : List Bool) :
    (packBits b).flatMap (encodeLength 8) = b ++ List.replicate (octetFill b.length) false := by
  simp only [packBits]
  rw [List.flatMap_map]
  have h : ∀ c ∈ List.toChunks 8 (b ++ List.replicate (octetFill b.length) false),
      encodeLength 8 (decodeLength c) = c := by
    intro c hc
    have hr := encodeLength_decodeLength c
    rwa [length_mem_packBits_chunks b c hc] at hr
  rw [List.flatMap_congr h, List.flatMap_id', List.flatten_toChunks]

/-- Chunking encoded octets followed by an octet-aligned tail keeps each prefix octet intact. -/
theorem toChunks_octets_append (hdr : List (Fin 256)) (T : List Bool) (hT : 8 ∣ T.length) :
    List.toChunks 8 ((hdr.flatMap fun o => encodeLength 8 o.val) ++ T) =
      hdr.map (fun o => encodeLength 8 o.val) ++ List.toChunks 8 T := by
  have hlen8 : ∀ o ∈ hdr, (encodeLength 8 o.val).length = 8 := fun o _ => length_encodeLength 8 o.val
  have hHl : (hdr.flatMap fun o => encodeLength 8 o.val).length = 8 * hdr.length :=
    List.length_flatMap_of_const_length _ hdr hlen8
  apply List.eq_of_flatten_eq_of_length_eq (k := 8) (by omega)
  · exact List.length_eq_of_mem_toChunks_of_dvd (by omega) _ (by
      rw [List.length_append, hHl]
      obtain ⟨m, hm⟩ := hT
      exact ⟨hdr.length + m, by rw [hm, Nat.mul_add]⟩)
  · intro c hc
    rcases List.mem_append.mp hc with hc | hc
    · obtain ⟨o, ho, rfl⟩ := List.mem_map.mp hc
      exact hlen8 o ho
    · exact List.length_eq_of_mem_toChunks_of_dvd (by omega) _ hT c hc
  · rw [List.flatten_toChunks, List.flatten_append, List.flatten_toChunks, List.flatMap_def]

end Cslib.Encoding.LittleEndianBitPacking
