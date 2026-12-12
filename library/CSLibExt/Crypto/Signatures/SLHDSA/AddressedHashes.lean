/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Init.Data.BitVec.Lemmas
public import Init.Data.UInt
public import Init.Data.Vector.Lemmas
public import Mathlib.Init

/-!
# SLH-DSA addresses and tweakable hash calls

Canonical addresses use the seven layouts of FIPS 205 §4.2. The 32-byte encoding uses
32-bit layers and 96-bit tree indices; the 22-byte SHA-2 form uses 8- and 64-bit fields,
respectively, so it represents only addresses that fit those widths. Unused words and
FORS layers are zero. The encodings put the most significant byte first.

The six calls of §4.1 have byte-indexed input and output lengths. Their §11 recipes are
parameterized by the appropriate digest, XOF, HMAC, and MGF1 functions. No primitive,
parameter-set validation, signing algorithm, or security property is supplied.

## References

* National Institute of Standards and Technology, *Stateless Hash-Based Digital Signature
  Standard*, FIPS 205 (2024), §§4.1–4.2, Figs. 2–9, pp. 11–14; §§11.1–11.2.2, Fig. 18,
  pp. 44–46. <https://doi.org/10.6028/NIST.FIPS.205>
-/

public section

namespace Cslib.Crypto.Signatures.SLHDSA

/-- **SLH-DSA address types.** The seven purposes distinguished by FIPS 205 §4.2, Figs. 3–9. -/
inductive AddressType where
  | wotsHash | wotsPK | tree | forsTree | forsRoots | wotsPRF | forsPRF

/-- **Address type code.** The byte codes of FIPS 205 §4.2: WOTS hash, WOTS public key,
tree, FORS tree, FORS roots, WOTS PRF, and FORS PRF have codes 0 through 6, respectively. -/
def AddressType.code : AddressType → BitVec 8
  | .wotsHash => 0
  | .wotsPK => 1
  | .tree => 2
  | .forsTree => 3
  | .forsRoots => 4
  | .wotsPRF => 5
  | .forsPRF => 6

/-- **Codes by type.** The byte code of each address type, in the order of FIPS 205 Figs. 3–9. -/
theorem AddressType.code_eq (t : AddressType) : t.code =
    match t with
    | .wotsHash => 0
    | .wotsPK => 1
    | .tree => 2
    | .forsTree => 3
    | .forsRoots => 4
    | .wotsPRF => 5
    | .forsPRF => 6 := by
  cases t <;> rfl

/-- **Type-code separation.** Equal one-byte codes imply equal SLH-DSA address types. -/
theorem AddressType.code_injective : Function.Injective AddressType.code := by
  intro a b h
  cases a <;> cases b <;> first | rfl | exact False.elim (by contradiction)

/-- **Canonical SLH-DSA addresses.** The layouts of FIPS 205 §4.2, Figs. 3–9 (pp. 12–14),
indexed by the bit widths of the layer and tree fields. Each variant holds only the
used 32-bit payload words; the FORS variants have no layer field because their layer is
zero. `Address 32 96` is the full form, and `Address 8 64` fits the compressed SHA-2 form.
The widths do not enforce the index bounds of a particular parameter set. -/
inductive Address (layerBits treeBits : Nat) where
  | wotsHash (layer : BitVec layerBits) (tree : BitVec treeBits) (keyPair chain hash : BitVec 32)
  | wotsPK (layer : BitVec layerBits) (tree : BitVec treeBits) (keyPair : BitVec 32)
  | tree (layer : BitVec layerBits) (tree : BitVec treeBits) (height index : BitVec 32)
  | forsTree (tree : BitVec treeBits) (keyPair height index : BitVec 32)
  | forsRoots (tree : BitVec treeBits) (keyPair : BitVec 32)
  | wotsPRF (layer : BitVec layerBits) (tree : BitVec treeBits) (keyPair chain : BitVec 32)
  | forsPRF (tree : BitVec treeBits) (keyPair index : BitVec 32)

variable {l t : Nat}

/-- **Address fields.** The layer, tree, type, and three concatenated 32-bit words, in
that order (FIPS 205 §4.2, Figs. 2–9). The words are `(keyPair, chain, hash)` for WOTS hash,
`(keyPair, 0, 0)` for WOTS public key and FORS roots, `(0, height, index)` for the tree,
`(keyPair, height, index)` for FORS tree, `(keyPair, chain, 0)` for WOTS PRF, and
`(keyPair, 0, index)` for FORS PRF. FORS addresses have layer zero. -/
def Address.fields : Address l t → BitVec l × BitVec t × AddressType × BitVec 96
  | .wotsHash l t k c h => (l, t, .wotsHash, k ++ c ++ h)
  | .wotsPK l t k => (l, t, .wotsPK, k ++ (0 : BitVec 64))
  | .tree l t h i => (l, t, .tree, (0 : BitVec 32) ++ h ++ i)
  | .forsTree t k h i => (0, t, .forsTree, k ++ h ++ i)
  | .forsRoots t k => (0, t, .forsRoots, k ++ (0 : BitVec 64))
  | .wotsPRF l t k c => (l, t, .wotsPRF, k ++ c ++ (0 : BitVec 32))
  | .forsPRF t k i => (0, t, .forsPRF, k ++ (0 : BitVec 32) ++ i)

/-- **Fields by address type.** The layer, tree, type and concatenated words of each
variant, with zeros in the positions prescribed by FIPS 205 §4.2, Figs. 3–9. -/
theorem Address.fields_eq (a : Address l t) : a.fields =
    match a with
    | .wotsHash l t k c h => (l, t, .wotsHash, k ++ c ++ h)
    | .wotsPK l t k => (l, t, .wotsPK, k ++ (0 : BitVec 64))
    | .tree l t h i => (l, t, .tree, (0 : BitVec 32) ++ h ++ i)
    | .forsTree t k h i => (0, t, .forsTree, k ++ h ++ i)
    | .forsRoots t k => (0, t, .forsRoots, k ++ (0 : BitVec 64))
    | .wotsPRF l t k c => (l, t, .wotsPRF, k ++ c ++ (0 : BitVec 32))
    | .forsPRF t k i => (0, t, .forsPRF, k ++ (0 : BitVec 32) ++ i) := by
  cases a <;> rfl

/-- **Full address encoding.** Concatenate the 32-bit layer, 96-bit tree, type code
zero-extended to 32 bits, and 96-bit payload, with earlier fields more significant
(FIPS 205 §4.2, Figs. 2–9, pp. 11–14). The result represents the 32 big-endian bytes. -/
def Address.encode (a : Address 32 96) : BitVec 256 :=
  let p := a.fields
  p.1 ++ p.2.1 ++ p.2.2.1.code.setWidth 32 ++ p.2.2.2

/-- **Full field layout.** For the concatenation from most to least significant bits, the
third field is the one-byte type code extended with three leading zero bytes. -/
theorem Address.encode_eq (a : Address 32 96) : a.encode =
    a.fields.1 ++ a.fields.2.1 ++ a.fields.2.2.1.code.setWidth 32 ++ a.fields.2.2.2 := by
  rfl

/-- **Compressed address encoding.** Concatenate the 8-bit layer, 64-bit tree, 8-bit type
code, and 96-bit payload in big-endian order (FIPS 205 §11.2, Fig. 18, p. 45). The input
widths exclude coordinates that would lose nonzero bits in the compressed representation. -/
def Address.encodeCompressed (a : Address 8 64) : BitVec 176 :=
  let p := a.fields
  p.1 ++ p.2.1 ++ p.2.2.1.code ++ p.2.2.2

/-- **Compressed field layout.** The 22-byte encoding concatenates the layer, tree, type
code and payload in order, with no extension of the type byte. -/
theorem Address.encodeCompressed_eq (a : Address 8 64) : a.encodeCompressed =
    a.fields.1 ++ a.fields.2.1 ++ a.fields.2.2.1.code ++ a.fields.2.2.2 := by
  rfl

private theorem append_eq_iff {m n : Nat} {a b : BitVec m} {c d : BitVec n} :
    a ++ c = b ++ d ↔ a = b ∧ c = d := by
  constructor
  · intro h
    exact ⟨by simpa only [BitVec.extractLsb'_append_eq_left] using
        congrArg (fun x : BitVec (m + n) => x.extractLsb' n m) h,
      by simpa only [BitVec.extractLsb'_append_eq_right] using
        congrArg (fun x : BitVec (m + n) => x.extractLsb' 0 n) h⟩
  · rintro ⟨rfl, rfl⟩
    rfl

/-- **Injectivity of the full address encoding.** Equal 32-byte encodings of canonical
SLH-DSA addresses imply equal addresses. -/
theorem Address.encode_injective : Function.Injective Address.encode := by
  intro a b h
  rw [encode_eq, encode_eq] at h
  obtain ⟨h, hp⟩ := (append_eq_iff (m := 160) (n := 96)).mp h
  obtain ⟨h, hk⟩ := (append_eq_iff (m := 128) (n := 32)).mp h
  obtain ⟨hl, ht⟩ := (append_eq_iff (m := 32) (n := 96)).mp h
  have hbits : a.fields.2.2.1.code = b.fields.2.2.1.code := by
    simpa only [BitVec.setWidth_setWidth_of_le _ (by decide : 8 ≤ 32), BitVec.setWidth_eq] using
      congrArg (fun x : BitVec 32 => x.setWidth 8) hk
  have hk' := AddressType.code_injective hbits
  clear hbits hk
  cases a <;> cases b <;> simp_all [fields, append_eq_iff (m := 64) (n := 32),
    append_eq_iff (m := 32) (n := 64), append_eq_iff (m := 32) (n := 32)]

/-- **Big-endian bytes.** Read a bit vector of width `8 * n` from the most significant
byte to the least significant, returning the empty list at `n = 0`. -/
def bytesBE {n : Nat} (x : BitVec (8 * n)) : List UInt8 :=
  List.ofFn fun i : Fin n => UInt8.ofNat ((x.extractLsb' (8 * (n - 1 - i.val)) 8).toNat)

/-- **Big-endian byte positions.** Byte `i` in list order is taken from bit offset
`8 * (n - 1 - i)` counted from the least significant bit. -/
theorem bytesBE_eq {n : Nat} (x : BitVec (8 * n)) : bytesBE x =
    List.ofFn (fun i : Fin n => UInt8.ofNat ((x.extractLsb' (8 * (n - 1 - i.val)) 8).toNat)) := by
  rfl

/-- **SLH-DSA hash-call interface.** For an address type `α`, the six deterministic calls
of FIPS 205 §4.1 (p. 11) have the indicated byte lengths. `n` is the seed/block length
and `m` the message-digest length. The message calls accept any byte list, including empty;
`Tℓ` accepts an `ℓ * n`-byte input for any `ℓ`, including zero. The record does not constrain
how the calls are computed or relate their values. -/
structure AddressedHashes (α : Type) (n m : Nat) where
  /-- **One-block hash.** Hash an `n`-byte block with the `n`-byte public seed and address. -/
  f : Vector UInt8 n → α → Vector UInt8 n → Vector UInt8 n
  /-- **Two-block hash.** Hash `2 * n` input bytes with the `n`-byte public seed and address. -/
  h : Vector UInt8 n → α → Vector UInt8 (2 * n) → Vector UInt8 n
  /-- **Multi-block hash.** Hash `ℓ * n` input bytes with the `n`-byte public seed and address. -/
  t : (ℓ : Nat) → Vector UInt8 n → α → Vector UInt8 (ℓ * n) → Vector UInt8 n
  /-- **Addressed PRF call.** Take the `n`-byte public seed, `n`-byte secret seed, then address. -/
  prf : Vector UInt8 n → Vector UInt8 n → α → Vector UInt8 n
  /-- **Message PRF call.** Take the `n`-byte PRF key, `n`-byte optional randomness value, and
  message bytes, returning an `n`-byte randomizer. -/
  prfMsg : Vector UInt8 n → Vector UInt8 n → List UInt8 → Vector UInt8 n
  /-- **Message hash call.** Take the `n`-byte randomizer, public seed and root, then message
  bytes, returning an `m`-byte digest. -/
  hMsg : Vector UInt8 n → Vector UInt8 n → Vector UInt8 n → List UInt8 → Vector UInt8 m

namespace AddressedHashes

/-- **SHAKE256 calls.** Implement FIPS 205 §11.1 (p. 44) via a supplied SHAKE256 function
whose output argument counts bytes (`n` or `m`, i.e. `8 * n` or `8 * m` bits).
The addressed calls hash the public seed, full address, then input (secret seed for PRF).
The message calls hash `SK.prf ‖ opt_rand ‖ M` and `R ‖ PK.seed ‖ PK.root ‖ M`, respectively. -/
def shake {n m : Nat} (shake256 : List UInt8 → (out : Nat) → Vector UInt8 out) :
    AddressedHashes (Address 32 96) n m :=
  let addressed := fun seed (address : Address 32 96) input =>
    shake256 (seed ++ bytesBE (n := 32) address.encode ++ input) n
  { f := fun seed address input => addressed seed.toList address input.toList
    h := fun seed address input => addressed seed.toList address input.toList
    t := fun _ seed address input => addressed seed.toList address input.toList
    prf := fun pkSeed skSeed address => addressed pkSeed.toList address skSeed.toList
    prfMsg := fun key rand msg => shake256 (key.toList ++ rand.toList ++ msg) n
    hMsg := fun rand seed root msg =>
      shake256 (rand.toList ++ seed.toList ++ root.toList ++ msg) m }

/-- **SHAKE256 call equations.** The addressed calls hash `PK.seed ‖ ADRS ‖ input`,
using the secret seed as the input to PRF. The message calls hash `SK.prf ‖ opt_rand ‖ M`
and `R ‖ PK.seed ‖ PK.root ‖ M`. Only the last call requests `m` bytes rather than `n`. -/
theorem shake_eq {n m : Nat} (shake256 : List UInt8 → (out : Nat) → Vector UInt8 out) :
    let calls := shake (n := n) (m := m) shake256
    let addressed := fun (s : Vector UInt8 n) (a : Address 32 96) input =>
      shake256 (s.toList ++ bytesBE (n := 32) a.encode ++ input) n
    (∀ s a x, calls.f s a x = addressed s a x.toList) ∧
    (∀ s a x, calls.h s a x = addressed s a x.toList) ∧
    (∀ ℓ s a x, calls.t ℓ s a x = addressed s a x.toList) ∧
    (∀ s k a, calls.prf s k a = addressed s a k.toList) ∧
    (∀ k r msg, calls.prfMsg k r msg = shake256 (k.toList ++ r.toList ++ msg) n) ∧
    (∀ r s root msg, calls.hMsg r s root msg =
      shake256 (r.toList ++ s.toList ++ root.toList ++ msg) m) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> intros <;> rfl

private def sha2Input {n : Nat} (block : Nat) (seed : Vector UInt8 n) (a : Address 8 64)
    (input : List UInt8) : List UInt8 :=
  seed.toList ++ List.replicate (block - n) 0 ++ bytesBE (n := 22) a.encodeCompressed ++ input

/-- **SHA2-128 calls.** Use the FIPS 205 §11.2.1 recipe (pp. 45–46) with the supplied SHA-256,
HMAC-SHA-256 and MGF1-SHA-256. The four addressed calls zero-pad the 16-byte public seed to
64 bytes and append the compressed address and input before hashing. These calls and the
HMAC of `opt_rand ‖ M` keyed by `SK.prf` retain the first 16 bytes. The message digest is
`m` bytes from MGF1 seeded by `R ‖ PK.seed ‖ SHA-256(R ‖ PK.seed ‖ PK.root ‖ M)`. -/
def sha2_128 {m : Nat} (sha256 : List UInt8 → Vector UInt8 32)
    (hmac256 : Vector UInt8 16 → List UInt8 → Vector UInt8 32)
    (mgf1Sha256 : List UInt8 → (out : Nat) → Vector UInt8 out) :
    AddressedHashes (Address 8 64) 16 m :=
  let addressed := fun s a x => (sha256 (sha2Input 64 s a x)).take 16
  { f := fun s a x => addressed s a x.toList
    h := fun s a x => addressed s a x.toList
    t := fun _ s a x => addressed s a x.toList
    prf := fun s k a => addressed s a k.toList
    prfMsg := fun k r msg => (hmac256 k (r.toList ++ msg)).take 16
    hMsg := fun r s root msg => mgf1Sha256
      (r.toList ++ s.toList ++ (sha256 (r.toList ++ s.toList ++ root.toList ++ msg)).toList) m }

/-- **SHA2-128 call equations.** All addressed inputs use 48 zero bytes after the seed
and the compressed address before the input; SHA-256 and HMAC-SHA-256 results are truncated
on the right. The message hash instead expands the untruncated digest with its prefix. -/
theorem sha2_128_eq {m : Nat} (sha256 : List UInt8 → Vector UInt8 32)
    (hmac256 : Vector UInt8 16 → List UInt8 → Vector UInt8 32)
    (mgf1Sha256 : List UInt8 → (out : Nat) → Vector UInt8 out) :
    let calls := sha2_128 (m := m) sha256 hmac256 mgf1Sha256
    let addressed := fun (s : Vector UInt8 16) (a : Address 8 64) x =>
      let input := s.toList ++ List.replicate 48 0 ++ bytesBE (n := 22) a.encodeCompressed ++ x
      (sha256 input).take 16
    (∀ s a x, calls.f s a x = addressed s a x.toList) ∧
    (∀ s a x, calls.h s a x = addressed s a x.toList) ∧
    (∀ ℓ s a x, calls.t ℓ s a x = addressed s a x.toList) ∧
    (∀ s k a, calls.prf s k a = addressed s a k.toList) ∧
    (∀ k r msg, calls.prfMsg k r msg = (hmac256 k (r.toList ++ msg)).take 16) ∧
    (∀ r s root msg, calls.hMsg r s root msg =
      let digest := sha256 (r.toList ++ s.toList ++ root.toList ++ msg)
      mgf1Sha256 (r.toList ++ s.toList ++ digest.toList) m) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> intros <;> rfl

/-- **SHA2-192 and SHA2-256 calls.** For `n = 24` or `n = 32`, use FIPS 205 §11.2.2
(p. 46). F and PRF pad the public seed to 64 bytes and use SHA-256; H and Tℓ pad it to
128 bytes and use SHA-512. In each case append the compressed address and the input to the
zero-padded seed. These four calls and HMAC-SHA-512 of `opt_rand ‖ M` keyed by `SK.prf`
retain the first `n` result bytes. The `m`-byte message digest comes from MGF1-SHA-512
seeded by `R ‖ PK.seed ‖ SHA-512(R ‖ PK.seed ‖ PK.root ‖ M)`. -/
def sha2_192_256 {n m : Nat} (hn : n = 24 ∨ n = 32)
    (sha256 : List UInt8 → Vector UInt8 32) (sha512 : List UInt8 → Vector UInt8 64)
    (hmac512 : Vector UInt8 n → List UInt8 → Vector UInt8 64)
    (mgf1Sha512 : List UInt8 → (out : Nat) → Vector UInt8 out) :
    AddressedHashes (Address 8 64) n m :=
  let narrow := fun s a x =>
    ((sha256 (sha2Input 64 s a x)).take n).cast (Nat.min_eq_left (by omega))
  let wide := fun s a x =>
    ((sha512 (sha2Input 128 s a x)).take n).cast (Nat.min_eq_left (by omega))
  { f := fun s a x => narrow s a x.toList
    h := fun s a x => wide s a x.toList
    t := fun _ s a x => wide s a x.toList
    prf := fun s k a => narrow s a k.toList
    prfMsg := fun k r msg =>
      ((hmac512 k (r.toList ++ msg)).take n).cast (Nat.min_eq_left (by omega))
    hMsg := fun r s root msg => mgf1Sha512
      (r.toList ++ s.toList ++ (sha512 (r.toList ++ s.toList ++ root.toList ++ msg)).toList) m }

/-- **SHA2-192 and SHA2-256 call equations.** For `n = 24` or `n = 32`, the F and PRF
fields use the 64-byte padded prefix and SHA-256; H and Tℓ use the 128-byte padded prefix
and SHA-512. PRFmsg uses HMAC-SHA-512. These five outputs retain their first `n` bytes;
Hmsg expands the randomizer, public seed, and full SHA-512 digest to `m` bytes. -/
theorem sha2_192_256_eq {n m : Nat} (hn : n = 24 ∨ n = 32)
    (sha256 : List UInt8 → Vector UInt8 32) (sha512 : List UInt8 → Vector UInt8 64)
    (hmac512 : Vector UInt8 n → List UInt8 → Vector UInt8 64)
    (mgf1Sha512 : List UInt8 → (out : Nat) → Vector UInt8 out) :
    let calls := sha2_192_256 (m := m) hn sha256 sha512 hmac512 mgf1Sha512
    let input := fun (block : Nat) (s : Vector UInt8 n) (a : Address 8 64) x =>
      s.toList ++ List.replicate (block - n) 0 ++ bytesBE (n := 22) a.encodeCompressed ++ x
    let narrow := fun s a x =>
      ((sha256 (input 64 s a x)).take n).cast (Nat.min_eq_left (by omega))
    let wide := fun s a x =>
      ((sha512 (input 128 s a x)).take n).cast (Nat.min_eq_left (by omega))
    (∀ s a x, calls.f s a x = narrow s a x.toList) ∧
    (∀ s a x, calls.h s a x = wide s a x.toList) ∧
    (∀ ℓ s a x, calls.t ℓ s a x = wide s a x.toList) ∧
    (∀ s k a, calls.prf s k a = narrow s a k.toList) ∧
    (∀ k r msg, calls.prfMsg k r msg =
      ((hmac512 k (r.toList ++ msg)).take n).cast (Nat.min_eq_left (by omega))) ∧
    (∀ r s root msg, calls.hMsg r s root msg =
      let digest := sha512 (r.toList ++ s.toList ++ root.toList ++ msg)
      mgf1Sha512 (r.toList ++ s.toList ++ digest.toList) m) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> intros <;> rfl

end AddressedHashes

end Cslib.Crypto.Signatures.SLHDSA
