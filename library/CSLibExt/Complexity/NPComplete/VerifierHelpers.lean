/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Computability.Complexity.Defs
public import CSLibExt.Computability.Complexity.Karp.SubsetSum
public import CSLibExt.Computability.Complexity.PolynomialEncoding.FrameLoop
public import CSLibExt.Computability.Complexity.PolynomialEncoding.StreamScan
import CSLibExt.Complexity.KeyTheorems.PHCollapse
import CSLibExt.Computability.Complexity.BoolClosure
import CSLibExt.Computability.Complexity.PolynomialEncoding.ListNat

/-!
# Helpers for NP-membership verifiers

Shared pieces of the polynomial-time verifiers of the NP-membership proofs in
`CSLibExt.Complexity.NPComplete`.

* `decodeVerify`: the verifier that decodes an instance and a certificate and runs a check on
  their raw bit strings, with its values on decodable and undecodable inputs
  (`decodeVerify_of_decode`, `decodeVerify_of_decode_none_left`,
  `decodeVerify_of_decode_none_right`) and its polynomial running time
  (`isPolyTime_decodeVerify`).
* `encodeSS_eq_delimit_append`: the frame form of SUBSET-SUM instances, used to hand numbers read
  from an input to the SUBSET-SUM verifier.
* `unframeBits_eq_of_bitDecode`: the payload of the encoding of a bit list reads back as that bit
  list.
-/

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete

open MetaMathlibExt BitstringEncoding Computability ComplexityTheory
open Cslib.Complexity.Karp (encodeSS)
open Cslib.Complexity.PolynomialEncoding.FrameLoop
open Cslib.Complexity.PolynomialEncoding.StreamScan
open MetaMathlibExt.ComplexityTheory.IsPolyTime (combine)

/-! ### The decode-and-check verifier -/

/-- **The decode-and-check verifier.** Let $\alpha$ and $\beta$ be types with bit-string
encodings, the instances and certificates of a problem, and let `checkRaw` be a Boolean check on
two bit strings. On a pair $(x, w)$ of bit strings, the verifier returns true exactly when $x$
decodes as an element of $\alpha$, $w$ decodes as an element of $\beta$, and `checkRaw x w` holds.

Source: derived here. -/
def decodeVerify (α β : Type) [BitstringEncoding α] [BitstringEncoding β]
    (checkRaw : List Bool → List Bool → Bool) (q : List Bool × List Bool) : Bool :=
  (bitDecode (α := α) q.1).isSome && (bitDecode (α := β) q.2).isSome && checkRaw q.1 q.2

variable {α β : Type} [BitstringEncoding α] [BitstringEncoding β]
  {checkRaw : List Bool → List Bool → Bool}

/-- **The decode-and-check verifier on decodable inputs.** Let $\alpha$ and $\beta$ be types with
bit-string encodings and let `checkRaw` be a Boolean check on two bit strings. If the bit string
$x$ decodes as an element of $\alpha$ and $w$ decodes as an element of $\beta$, then the
decode-and-check verifier on $(x, w)$ returns `checkRaw x w`.

Source: derived here. -/
theorem decodeVerify_of_decode {x w : List Bool} {i : α} {c : β} (hx : bitDecode x = some i)
    (hw : bitDecode w = some c) : decodeVerify α β checkRaw (x, w) = checkRaw x w := by
  simp [decodeVerify, hx, hw]

/-- **The decode-and-check verifier on an undecodable instance.** Let $\alpha$ and $\beta$ be
types with bit-string encodings and let `checkRaw` be a Boolean check on two bit strings. If the
bit string $x$ does not decode as an element of $\alpha$, then the decode-and-check verifier
returns false on $(x, w)$ for every bit string $w$.

Source: derived here. -/
theorem decodeVerify_of_decode_none_left {x : List Bool} (hx : bitDecode (α := α) x = none)
    (w : List Bool) : decodeVerify α β checkRaw (x, w) = false := by
  simp [decodeVerify, hx]

/-- **The decode-and-check verifier on an undecodable certificate.** Let $\alpha$ and $\beta$ be
types with bit-string encodings and let `checkRaw` be a Boolean check on two bit strings. If the
bit string $w$ does not decode as an element of $\beta$, then the decode-and-check verifier
returns false on $(x, w)$ for every bit string $x$.

Source: derived here. -/
theorem decodeVerify_of_decode_none_right {w : List Bool} (hw : bitDecode (α := β) w = none)
    (x : List Bool) : decodeVerify α β checkRaw (x, w) = false := by
  simp [decodeVerify, hw]

/-- **The decode-and-check verifier is polynomial-time.** Let $\alpha$ and $\beta$ be types with
bit-string encodings whose decodability is polynomial-time checkable, and let `checkRaw` be a
Boolean check on two bit strings such that $s \mapsto$ `checkRaw (X s) (W s)` is polynomial-time
for all polynomial-time maps $X$ and $W$ on bit strings. Then the decode-and-check verifier,
on pairs of bit strings, is polynomial-time computable.

Source: derived here. -/
theorem isPolyTime_decodeVerify (hα : PolyDecodable α) (hβ : PolyDecodable β)
    (hcheck : ∀ {X W : List Bool → List Bool}, IsPolyTime X → IsPolyTime W →
      IsPolyTime fun s => checkRaw (X s) (W s)) :
    IsPolyTime (decodeVerify α β checkRaw) := by
  have hu : IsPolyTime unframeBits := polyBlocks _ _ _
  have hX := polyFirstFrame.comp hu
  have hW := polyAfterFrame.comp hu
  have h := combine Bool.and (combine Bool.and (hα _ hX) (hβ _ hW)) (hcheck hX hW)
  refine MetaMathlibExt.Complexity.KeyTheorems.PHCollapse.polyFromRaw h fun q => ?_
  obtain ⟨x, w⟩ := q
  have he : bitEncode (x, w) = delimit (bitEncode x) ++ bitEncode w := rfl
  simp only [he, Function.comp_apply, firstFrame_delimit, afterFrame_delimit,
    unframeBits_encode, decodeVerify]

/-! ### Numbers read inside frames -/

/-- **SUBSET-SUM instances as frames.** The encoding of the SUBSET-SUM instance with the list of
numbers $a$ and the target $t$ is the frame of the binary encoding of $t$ followed by the
encoding of the list $a$.

Source: derived here. -/
theorem encodeSS_eq_delimit_append (as : List ℕ) (t : ℕ) :
    encodeSS as t = delimit (encodeNat t) ++ bitEncode as := by
  rw [encodeSS]
  congr 1
  induction as with
  | nil => rfl
  | cons a as ih =>
    rw [List.flatMap_cons, ih]
    rfl

/-! ### Reading back a bit list -/

/-- **Reading back an encoded bit list.** If a bit string $m$ decodes as the list of bits $v$,
then the payload bits of the frames of $m$, read in order, form $v$.

Source: derived here. -/
theorem unframeBits_eq_of_bitDecode {m v : List Bool}
    (h : bitDecode (α := List Bool) m = some v) : unframeBits m = v := by
  change (undelimitBlocks m).bind (List.mapM bitDecode) = some v at h
  obtain ⟨bs, hb, hm⟩ := Option.bind_eq_some_iff.mp h
  have hf := List.mapM_eq_some_iff_forall₂.mp hm
  rw [Cslib.Complexity.PolynomialEncoding.blocks_decode_sound hb]
  clear h hb hm
  induction hf with
  | nil => simp [unframeBits]
  | cons hba _ ih =>
    rw [bool_eq_of_decode hba]
    simp only [List.map_cons, List.flatten_cons]
    simp only [unframeBits] at ih ⊢
    rw [blocks_frame, ih]
    rfl

end MetaMathlibExt.Complexity.NPComplete
