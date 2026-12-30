/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Crypto.Framework.Asymptotic
public import Mathlib.Data.Fintype.Vector
public import MathlibExt.Computability.Complexity
import CSLibExt.Computability.Complexity.PolynomialEncoding.ZipXor

/-!
# Malleability of random-IV stream encryption

Random-IV stream encryption with IV length `n`, key distribution `gen` and keystream function
`ks`, where `ks k iv ℓ` is an `ℓ`-bit keystream for the key `k` and the `n`-bit IV `iv`, encrypts a
bit string `m` under the key `k` as `iv ‖ (ks k iv |m| ⊕ m)` for a uniform `n`-bit IV `iv`.
Randomized counter mode, OFB mode and the one-block PRF cipher encrypt their messages this way,
each with its own keystream function. Bit strings are lists of booleans of any length, and `a ⊕ b`
is their bitwise exclusive or `List.zipWith xor a b`, which is as long as the shorter of `a`
and `b`.

* `ivStreamEnc ks k iv m` is the ciphertext `iv ‖ (ks k iv |m| ⊕ m)`, and `randomIVStream n gen ks`
  the scheme, a `SymmEncScheme` of `CSLibExt.Crypto.Framework.Games`. Its decryption reads the IV
  from the first `n` bits of a ciphertext and XORs the rest with the keystream of the same length
  that this IV gives; it fails on ciphertexts shorter than `n` bits. Every IV can occur
  (`ivStreamEnc_mem_support`), and the scheme is correct (`correct_randomIVStream`).
* `maskBody n (c, Δ)` keeps the first `n` bits of `c` and XORs the mask `Δ` into the rest. It takes
  the ciphertext and the mask alone, and it is computable in polynomial time
  (`isPolyTime_maskBody`, from `CSLibExt.Computability.Complexity.PolynomialEncoding.ZipXor`).
* `maskBody_ivStreamEnc`, `dec_ivStreamEnc`: for `|m| ≤ |Δ|`, `maskBody n` sends the ciphertext
  `ivStreamEnc ks k iv m` to `ivStreamEnc ks k iv (m ⊕ Δ)`, which decrypts to `m ⊕ Δ`.
* `bitFlipAdversary n m₀ m₁` challenges with `(m₀, m₁)`, asks for the decryption of the challenge
  ciphertext with `maskBody n` flipping the first bit of its body, flips that bit back and outputs
  whether it got `m₁`. For distinct `m₀` and `m₁` of equal length it makes one query and wins the
  CCA indistinguishability experiment `ccaGame` with probability `1` (`ccaGame_bitFlipAdversary`,
  `ccaAdvantage_bitFlipAdversary`).
* `randomIVStream_malleable` puts these together.
* `randomIVStreamFixed n L gen ks` is the scheme on `L`-bit messages (`List.Vector Bool L`): it
  encrypts as `randomIVStream`, and its decryption fails also when the decrypted message does not
  have `L` bits. It is correct (`correct_randomIVStreamFixed`), and every ciphertext has `n + L`
  bits (`length_of_mem_support_randomIVStreamFixed`). For two distinct `L`-bit messages the
  bit-flip adversary `bitFlipAdversaryFixed` wins its CCA experiment with probability `1`
  (`ccaAdvantage_bitFlipAdversaryFixed`). So no family of these schemes with `L ≥ 1` at every
  parameter is polynomial-query CCA secure, whatever the nonempty coin types of its adversaries
  (`not_polyQueryCCASecure_randomIVStreamFixed`).

**Known simplifications.** The framework's message space is a type. For `randomIVStream` it is all
bit strings, so its CCA experiment does not itself require the two challenge messages to have equal
length, as Katz and Yung's Definition 1 does. A ciphertext of an `ℓ`-bit message has `n + ℓ` bits
(`length_ivStreamEnc`), so an adversary that makes no query, challenges with two messages of
different lengths and reads the length of the challenge ciphertext wins with probability `1`, as
it does against every scheme whose ciphertext length determines the message length: security in
that experiment fails for a reason that has nothing to do with malleability. The adversary of
`randomIVStream_malleable` challenges with two messages of equal length, and the asymptotic
statement is made for `randomIVStreamFixed`, whose ciphertexts all have the same length.
`PolyQueryCCASecure` bounds the number of queries only: the framework measures adversaries by
their oracle queries and has no running-time model for them
(`CSLibExt.Crypto.Framework.Asymptotic`).

## References

* J. Katz and M. Yung, *Unforgeable Encryption and Chosen Ciphertext Secure Modes of Operation*,
  Fast Software Encryption (FSE 2000), LNCS 1978, Springer, 2001, pp. 284–299, Sections 2
  (Definition 1) and 3.3.
* D. Boneh and V. Shoup, *A Graduate Course in Applied Cryptography*, version 0.6, 2023,
  Sections 3.3.2 and 9.2.1.
-/

@[expose] public section

namespace Cslib.Crypto.Modes

open Cslib.Crypto.Framework MetaMathlibExt.ComplexityTheory

/-! ### Bitwise exclusive or -/

private theorem zipWith_xor_assoc : ∀ a b c : List Bool,
    List.zipWith xor (List.zipWith xor a b) c = List.zipWith xor a (List.zipWith xor b c)
  | [], _, _ => rfl
  | _ :: _, [], _ => rfl
  | _ :: _, _ :: _, [] => rfl
  | x :: a, y :: b, z :: c => by
    simp [zipWith_xor_assoc a b c]

private theorem zipWith_xor_zipWith_xor_self : ∀ a b : List Bool, b.length ≤ a.length →
    List.zipWith xor a (List.zipWith xor a b) = b
  | _, [], _ => by simp
  | [], _ :: _, h => by simp at h
  | x :: a, y :: b, h => by
    simp [zipWith_xor_zipWith_xor_self a b (by simpa using h)]

private theorem zipWith_xor_zipWith_xor_right : ∀ a b : List Bool, a.length ≤ b.length →
    List.zipWith xor (List.zipWith xor a b) b = a
  | [], _, _ => by simp
  | _ :: _, [], h => by simp at h
  | x :: a, y :: b, h => by
    simp [zipWith_xor_zipWith_xor_right a b (by simpa using h)]

private theorem zipWith_xor_replicate_append : ∀ (c : List Bool) (n : ℕ) (d : List Bool),
    List.zipWith xor c (List.replicate n false ++ d) = c.take n ++ List.zipWith xor (c.drop n) d
  | [], _, _ => by simp
  | _ :: _, 0, _ => by simp
  | x :: c, n + 1, d => by
    simp [List.replicate_succ, zipWith_xor_replicate_append c n d]

/-! ### The scheme, the transformation and the adversary -/

section Scheme

variable {K : Type} {n : ℕ}

/-- **Ciphertext of random-IV stream encryption.** Let `ks` be a keystream function, which maps a
key $k$, an $n$-bit IV and a length $\ell$ to $\ell$ keystream bits. The ciphertext of a message
$m$ under the key $k$ and the IV is
$\mathrm{IV} \,\|\, (\mathrm{ks}(k, \mathrm{IV}, |m|) \oplus m)$: the IV followed by the bitwise
XOR of $m$ with the $|m|$ keystream bits $\mathrm{ks}(k, \mathrm{IV}, |m|)$.

Source: as defined on the repository page `random-iv-stream-encryption-malleability.md` in the
folder `block-cipher-modes-of-operation/` of
`graph/roadmap/ComputerScience/cryptography/symmetric-key/`, which credits Jonathan Katz and Moti
Yung, *Unforgeable Encryption and Chosen Ciphertext Secure Modes of Operation*, Fast Software
Encryption (FSE 2000), LNCS 1978, Springer, 2001, pp. 284–299 (Sections 2 and 3.3) (not read;
unverified). -/
def ivStreamEnc (ks : K → List.Vector Bool n → (ℓ : ℕ) → List.Vector Bool ℓ) (k : K)
    (iv : List.Vector Bool n) (m : List Bool) : List Bool :=
  iv.toList ++ List.zipWith xor (ks k iv m.length).toList m

variable (n) in
/-- **Random-IV stream encryption.** For an IV length $n$, a key distribution `gen` and a keystream
function `ks`, the cipher draws its key from `gen` and encrypts a message $m$ under the key $k$ as
$\mathrm{IV} \,\|\, (\mathrm{ks}(k, \mathrm{IV}, |m|) \oplus m)$ (`ivStreamEnc`) for a uniform
$n$-bit IV. Decryption reads the IV from the first $n$ bits of the ciphertext and XORs the rest
with the keystream for that key and IV. That decryption fails on ciphertexts shorter than $n$ bits
is introduced here.

Source: as defined on the repository page `random-iv-stream-encryption-malleability.md` in the
folder `block-cipher-modes-of-operation/` of
`graph/roadmap/ComputerScience/cryptography/symmetric-key/`, which credits Jonathan Katz and Moti
Yung, *Unforgeable Encryption and Chosen Ciphertext Secure Modes of Operation*, Fast Software
Encryption (FSE 2000), LNCS 1978, Springer, 2001, pp. 284–299 (Sections 2 and 3.3) (not read;
unverified). -/
noncomputable def randomIVStream (gen : PMF K)
    (ks : K → List.Vector Bool n → (ℓ : ℕ) → List.Vector Bool ℓ) :
    SymmEncScheme (List Bool) K (List Bool) where
  gen := gen
  enc k m := (Cslib.Probability.PMF.uniformOfFintype (List.Vector Bool n)).map
    fun iv => ivStreamEnc ks k iv m
  dec k c := if h : n ≤ c.length then
      some (List.zipWith xor (ks k ⟨c.take n, List.length_take_of_le h⟩ (c.length - n)).toList
        (c.drop n))
    else none

/-- **Masking the body of a ciphertext.** For an IV length $n$ and a pair $(c, \Delta)$ of a
ciphertext $c$ and a mask $\Delta$, the result keeps the first $n$ bits of $c$, the IV, and
replaces the remaining bits of $c$, the body, by their bitwise XOR with $\Delta$, computed by
`List.zipWith`, which stops at the shorter of the body and $\Delta$: a mask longer than the body
is truncated, and a body longer than the mask is cut to the mask's length.

Source: as defined on the repository page `random-iv-stream-encryption-malleability.md` in the
folder `block-cipher-modes-of-operation/` of
`graph/roadmap/ComputerScience/cryptography/symmetric-key/`, which credits Jonathan Katz and Moti
Yung, *Unforgeable Encryption and Chosen Ciphertext Secure Modes of Operation*, Fast Software
Encryption (FSE 2000), LNCS 1978, Springer, 2001, pp. 284–299 (Sections 2 and 3.3) (not read;
unverified). -/
def maskBody (n : ℕ) (p : List Bool × List Bool) : List Bool :=
  p.1.take n ++ List.zipWith xor (p.1.drop n) p.2

-- The mask that flips the first bit of an `ℓ`-bit body.
def flipFirst (ℓ : ℕ) : List Bool := true :: List.replicate (ℓ - 1) false

-- The CCA adversary with coins `coins`, which it ignores: it challenges with `(m₀, m₁)`, asks for
-- the decryption of the challenge ciphertext with the first bit of its body flipped, flips that
-- bit back in the answer and guesses `true` exactly when it obtains `m₁`.
def bitFlipAdversary (n : ℕ) (m₀ m₁ : List Bool) {R : Type} (coins : PMF R) :
    CCAAdversary (List Bool) (List Bool) R where
  coins := coins
  run _ := .pure ((m₀, m₁), fun c =>
    .liftBind (.inr (maskBody n (c, flipFirst m₀.length))) fun a =>
      .pure (decide (Option.map (fun m => List.zipWith xor m (flipFirst m₀.length)) a = some m₁)))

variable (ks : K → List.Vector Bool n → (ℓ : ℕ) → List.Vector Bool ℓ)

/-! ### Malleability -/

theorem length_ivStreamEnc (k : K) (iv : List.Vector Bool n) (m : List Bool) :
    (ivStreamEnc ks k iv m).length = n + m.length := by
  simp [ivStreamEnc]

theorem ivStreamEnc_mem_support (gen : PMF K) (k : K) (iv : List.Vector Bool n) (m : List Bool) :
    ivStreamEnc ks k iv m ∈ ((randomIVStream n gen ks).enc k m).support :=
  (PMF.mem_support_map_iff _ _ _).2
    ⟨iv, (Cslib.Probability.PMF.mem_support_uniformOfFinset_iff _ _).2 (Finset.mem_univ _), rfl⟩

theorem maskBody_ivStreamEnc (k : K) (iv : List.Vector Bool n) (m Δ : List Bool)
    (h : m.length ≤ Δ.length) :
    maskBody n (ivStreamEnc ks k iv m, Δ) = ivStreamEnc ks k iv (List.zipWith xor m Δ) := by
  have hl : (List.zipWith xor m Δ).length = m.length := by simp [h]
  simp only [maskBody, ivStreamEnc]
  rw [List.take_left' (by simp), List.drop_left' (by simp), zipWith_xor_assoc, hl]

theorem dec_ivStreamEnc (gen : PMF K) (k : K) (iv : List.Vector Bool n) (m : List Bool) :
    (randomIVStream n gen ks).dec k (ivStreamEnc ks k iv m) = some m := by
  have hlen := length_ivStreamEnc ks k iv m
  simp only [randomIVStream]
  split
  · rename_i hn
    have hiv : (⟨(ivStreamEnc ks k iv m).take n, List.length_take_of_le hn⟩ :
        List.Vector Bool n) = iv :=
      Subtype.ext (List.take_left' (List.Vector.toList_length iv))
    rw [hiv, hlen, Nat.add_sub_cancel_left, ivStreamEnc, List.drop_left' (by simp),
      zipWith_xor_zipWith_xor_self _ _ (by simp)]
  · omega

theorem correct_randomIVStream (gen : PMF K) : (randomIVStream n gen ks).Correct := by
  intro k _ m c hc
  obtain ⟨iv, -, rfl⟩ := (PMF.mem_support_map_iff _ _ _).1 hc
  exact dec_ivStreamEnc ks gen k iv m

theorem isPolyTime_maskBody (n : ℕ) : IsPolyTime (maskBody n) := by
  have h : maskBody n = fun p : List Bool × List Bool =>
      List.zipWith xor p.1 (List.replicate n false ++ p.2) :=
    funext fun p => (zipWith_xor_replicate_append p.1 n p.2).symm
  rw [h]
  exact Cslib.Complexity.PolynomialEncoding.ZipXor.isPolyTime_zipWith_xor_replicate n

/-! ### The chosen-ciphertext attack -/

-- Flipping a bit of the body changes the ciphertext.
private theorem maskBody_true_cons_ne {c : List Bool} (hc : n < c.length) (Δ : List Bool) :
    maskBody n (c, true :: Δ) ≠ c := by
  intro h
  obtain ⟨x, t, hxt⟩ : ∃ x t, c.drop n = x :: t := by
    cases hd : c.drop n with
    | nil => rw [List.drop_eq_nil_iff] at hd; omega
    | cons x t => exact ⟨x, t, rfl⟩
  have h2 : c.take n ++ ((x ^^ true) :: List.zipWith xor t Δ) = c.take n ++ (x :: t) := by
    rw [← hxt, List.take_append_drop]
    simpa [maskBody, hxt] using h
  simp at h2

private theorem length_flipFirst {ℓ : ℕ} (h : 0 < ℓ) : (flipFirst ℓ).length = ℓ := by
  simp [flipFirst]
  omega

-- A decryption query for a ciphertext other than the challenge is answered by `Dec_k`.
private theorem evalPMF_ccaOracle_inr {M K' C : Type} [DecidableEq C] (S : SymmEncScheme M K' C)
    (k : K') {ch c : C} (h : ch ≠ c) (f : Option M → Bool) :
    FreeM.evalPMF (ccaOracle S k (some ch))
      (PFunctor.FreeM.liftBind (P := CCASig M C) (Sum.inr c) fun a => .pure (f a)) =
      PMF.pure (f (S.dec k c)) := by
  rw [FreeM.evalPMF_liftBind]
  change (PMF.pure (if some ch = some c then (none : Option M) else S.dec k c)).bind
    (fun a : Option M => FreeM.evalPMF (ccaOracle S k (some ch))
      (PFunctor.FreeM.pure (P := CCASig M C) (f a))) = _
  have hc : ¬ (some ch = some c) := by simpa using h
  simp only [hc, ite_false, PMF.pure_bind]
  rfl

theorem queryBounded_bitFlipAdversary (n : ℕ) (m₀ m₁ : List Bool) {R : Type} (coins : PMF R) :
    (bitFlipAdversary n m₀ m₁ coins).QueryBounded 1 :=
  fun _ _ _ => trivial

theorem ccaExp_bitFlipAdversary (gen : PMF K) {m₀ m₁ : List Bool}
    (hlen : m₀.length = m₁.length) (hne : m₀ ≠ m₁) {R : Type} (coins : PMF R) (b : Bool) :
    ccaExp (randomIVStream n gen ks) (bitFlipAdversary n m₀ m₁ coins) b = PMF.pure b := by
  have hpos : 0 < m₀.length := by
    rcases m₀ with _ | ⟨x, m₀⟩
    · rcases m₁ with _ | ⟨y, m₁⟩
      · exact absurd rfl hne
      · simp at hlen
    · simp
  have hΔ : (pick (m₀, m₁) b).length ≤ (flipFirst m₀.length).length := by
    rw [length_flipFirst hpos]
    cases b <;> simp [hlen]
  have henc : ∀ k m, (randomIVStream n gen ks).enc k m =
      (Cslib.Probability.PMF.uniformOfFintype (List.Vector Bool n)).map
        fun iv => ivStreamEnc ks k iv m := fun _ _ => rfl
  have key : ∀ k iv, FreeM.evalPMF (ccaOracle (randomIVStream n gen ks) k
      (some (ivStreamEnc ks k iv (pick (m₀, m₁) b))))
      (PFunctor.FreeM.liftBind (P := CCASig (List Bool) (List Bool))
        (Sum.inr (maskBody n (ivStreamEnc ks k iv (pick (m₀, m₁) b), flipFirst m₀.length)))
        fun a => PFunctor.FreeM.pure
          (decide (Option.map (fun m => List.zipWith xor m (flipFirst m₀.length)) a = some m₁))) =
      PMF.pure b := by
    intro k iv
    have hne' : ivStreamEnc ks k iv (pick (m₀, m₁) b) ≠
        maskBody n (ivStreamEnc ks k iv (pick (m₀, m₁) b), flipFirst m₀.length) := by
      intro h
      refine maskBody_true_cons_ne ?_ (List.replicate (m₀.length - 1) false) h.symm
      rw [length_ivStreamEnc]
      cases b <;> simp [← hlen, hpos]
    refine (evalPMF_ccaOracle_inr _ _ hne' _).trans ?_
    rw [maskBody_ivStreamEnc ks k iv _ _ hΔ, dec_ivStreamEnc, Option.map_some,
      zipWith_xor_zipWith_xor_right _ _ hΔ]
    cases b <;> simp [hne]
  simp only [ccaExp, bitFlipAdversary, FreeM.evalPMF_pure', PMF.pure_bind, henc, PMF.bind_map,
    Function.comp_def, key, PMF.bind_const]

theorem ccaGame_bitFlipAdversary (gen : PMF K) {m₀ m₁ : List Bool}
    (hlen : m₀.length = m₁.length) (hne : m₀ ≠ m₁) {R : Type} (coins : PMF R) :
    ccaGame (randomIVStream n gen ks) (bitFlipAdversary n m₀ m₁ coins) = PMF.pure true := by
  simp only [ccaGame, bitGame, ccaExp_bitFlipAdversary ks gen hlen hne, PMF.pure_map,
    beq_self_eq_true, PMF.bind_const]

theorem ccaAdvantage_bitFlipAdversary (gen : PMF K) {m₀ m₁ : List Bool}
    (hlen : m₀.length = m₁.length) (hne : m₀ ≠ m₁) {R : Type} (coins : PMF R) :
    ccaAdvantage (randomIVStream n gen ks) (bitFlipAdversary n m₀ m₁ coins) = 1 / 2 := by
  rw [ccaAdvantage, ccaGame_bitFlipAdversary ks gen hlen hne]
  norm_num [guessAdvantage]

/-! ### Messages of a fixed length -/

variable (n) in
-- Random-IV stream encryption on `L`-bit messages: it encrypts as `randomIVStream`, and its
-- decryption fails also when the decrypted message does not have `L` bits.
noncomputable def randomIVStreamFixed (L : ℕ) (gen : PMF K)
    (ks : K → List.Vector Bool n → (ℓ : ℕ) → List.Vector Bool ℓ) :
    SymmEncScheme (List.Vector Bool L) K (List Bool) where
  gen := gen
  enc k m := (randomIVStream n gen ks).enc k m.toList
  dec k c := ((randomIVStream n gen ks).dec k c).bind fun m =>
    if h : m.length = L then some ⟨m, h⟩ else none

-- The bit-flip adversary on `L`-bit messages.
def bitFlipAdversaryFixed (n L : ℕ) (m₀ m₁ : List.Vector Bool L) {R : Type} (coins : PMF R) :
    CCAAdversary (List.Vector Bool L) (List Bool) R where
  coins := coins
  run _ := .pure ((m₀, m₁), fun c =>
    .liftBind (.inr (maskBody n (c, flipFirst L))) fun a =>
      .pure (decide (Option.map (fun m => List.zipWith xor m.toList (flipFirst L)) a =
        some m₁.toList)))

theorem dec_randomIVStreamFixed_ivStreamEnc (L : ℕ) (gen : PMF K) (k : K)
    (iv : List.Vector Bool n) (m : List Bool) :
    (randomIVStreamFixed n L gen ks).dec k (ivStreamEnc ks k iv m) =
      if h : m.length = L then some ⟨m, h⟩ else none := by
  change ((randomIVStream n gen ks).dec k (ivStreamEnc ks k iv m)).bind _ = _
  rw [dec_ivStreamEnc]
  rfl

-- Every ciphertext of an `L`-bit message has `n + L` bits.
theorem length_of_mem_support_randomIVStreamFixed (L : ℕ) (gen : PMF K) (k : K)
    (m : List.Vector Bool L) {c : List Bool}
    (hc : c ∈ ((randomIVStreamFixed n L gen ks).enc k m).support) : c.length = n + L := by
  obtain ⟨iv, -, rfl⟩ := (PMF.mem_support_map_iff _ _ _).1 hc
  rw [length_ivStreamEnc, List.Vector.toList_length]

theorem correct_randomIVStreamFixed (L : ℕ) (gen : PMF K) :
    (randomIVStreamFixed n L gen ks).Correct := by
  intro k _ m c hc
  obtain ⟨iv, -, rfl⟩ := (PMF.mem_support_map_iff _ _ _).1 hc
  rw [dec_randomIVStreamFixed_ivStreamEnc]
  split
  · rfl
  · exact absurd (List.Vector.toList_length m) ‹_›

theorem queryBounded_bitFlipAdversaryFixed (n L : ℕ) (m₀ m₁ : List.Vector Bool L) {R : Type}
    (coins : PMF R) : (bitFlipAdversaryFixed n L m₀ m₁ coins).QueryBounded 1 :=
  fun _ _ _ => trivial

theorem ccaExp_bitFlipAdversaryFixed (gen : PMF K) {L : ℕ} {m₀ m₁ : List.Vector Bool L}
    (hne : m₀ ≠ m₁) {R : Type} (coins : PMF R) (b : Bool) :
    ccaExp (randomIVStreamFixed n L gen ks) (bitFlipAdversaryFixed n L m₀ m₁ coins) b =
      PMF.pure b := by
  have hpos : 0 < L := by
    rcases Nat.eq_zero_or_pos L with rfl | h
    · exact absurd ((List.Vector.eq_nil m₀).trans (List.Vector.eq_nil m₁).symm) hne
    · exact h
  have hΔ : (pick (m₀, m₁) b).toList.length ≤ (flipFirst L).length := by
    rw [length_flipFirst hpos, List.Vector.toList_length]
  have hx : (List.zipWith xor (pick (m₀, m₁) b).toList (flipFirst L)).length = L := by
    rw [List.length_zipWith, List.Vector.toList_length, length_flipFirst hpos, Nat.min_self]
  have henc : ∀ k m, (randomIVStreamFixed n L gen ks).enc k m =
      (Cslib.Probability.PMF.uniformOfFintype (List.Vector Bool n)).map
        fun iv => ivStreamEnc ks k iv m.toList := fun _ _ => rfl
  have key : ∀ k iv, FreeM.evalPMF (ccaOracle (randomIVStreamFixed n L gen ks) k
      (some (ivStreamEnc ks k iv (pick (m₀, m₁) b).toList)))
      (PFunctor.FreeM.liftBind (P := CCASig (List.Vector Bool L) (List Bool))
        (Sum.inr (maskBody n (ivStreamEnc ks k iv (pick (m₀, m₁) b).toList, flipFirst L)))
        fun a => PFunctor.FreeM.pure
          (decide (Option.map (fun m => List.zipWith xor m.toList (flipFirst L)) a =
            some m₁.toList))) =
      PMF.pure b := by
    intro k iv
    have hne' : ivStreamEnc ks k iv (pick (m₀, m₁) b).toList ≠
        maskBody n (ivStreamEnc ks k iv (pick (m₀, m₁) b).toList, flipFirst L) := by
      intro h
      refine maskBody_true_cons_ne ?_ (List.replicate (L - 1) false) h.symm
      rw [length_ivStreamEnc, List.Vector.toList_length]
      omega
    have hmap : Option.map (fun m : List.Vector Bool L => List.zipWith xor m.toList (flipFirst L))
        ((randomIVStreamFixed n L gen ks).dec k
          (maskBody n (ivStreamEnc ks k iv (pick (m₀, m₁) b).toList, flipFirst L))) =
        some (pick (m₀, m₁) b).toList := by
      rw [maskBody_ivStreamEnc ks k iv _ _ hΔ, dec_randomIVStreamFixed_ivStreamEnc]
      split
      · exact congrArg some (zipWith_xor_zipWith_xor_right _ _ hΔ)
      · contradiction
    refine (evalPMF_ccaOracle_inr _ _ hne' _).trans ?_
    rw [hmap]
    cases b
    · simp [List.Vector.toList_injective.ne hne]
    · simp
  simp only [ccaExp, bitFlipAdversaryFixed, FreeM.evalPMF_pure', PMF.pure_bind, henc,
    PMF.bind_map, Function.comp_def, key, PMF.bind_const]

theorem ccaAdvantage_bitFlipAdversaryFixed (gen : PMF K) {L : ℕ} {m₀ m₁ : List.Vector Bool L}
    (hne : m₀ ≠ m₁) {R : Type} (coins : PMF R) :
    ccaAdvantage (randomIVStreamFixed n L gen ks) (bitFlipAdversaryFixed n L m₀ m₁ coins) =
      1 / 2 := by
  rw [ccaAdvantage, ccaGame]
  simp only [bitGame, ccaExp_bitFlipAdversaryFixed ks gen hne, PMF.pure_map, beq_self_eq_true,
    PMF.bind_const]
  norm_num [guessAdvantage]

end Scheme

-- Two distinct `L`-bit messages, for `L ≥ 1`.
private theorem replicate_false_ne_replicate_true {L : ℕ} (hL : 0 < L) :
    (⟨List.replicate L false, List.length_replicate⟩ : List.Vector Bool L) ≠
      ⟨List.replicate L true, List.length_replicate⟩ := by
  intro h
  obtain ⟨L', rfl⟩ := Nat.exists_eq_succ_of_ne_zero hL.ne'
  have := congrArg Subtype.val h
  simp [List.replicate_succ] at this

-- No family of random-IV stream encryption schemes on messages of a fixed positive length is
-- polynomial-query CCA secure: the one-query bit-flip adversaries have advantage `1/2` at every
-- parameter. At the parameter `s` every ciphertext has `ℓ s + L s` bits
-- (`length_of_mem_support_randomIVStreamFixed`), so its length reveals nothing.
theorem not_polyQueryCCASecure_randomIVStreamFixed {K : ℕ → Type} (ℓ L : ℕ → ℕ)
    (hL : ∀ s, 0 < L s) (gen : (s : ℕ) → PMF (K s))
    (ks : (s : ℕ) → K s → List.Vector Bool (ℓ s) → (j : ℕ) → List.Vector Bool j)
    (R : ℕ → Type) [∀ s, Nonempty (R s)] :
    ¬ PolyQueryCCASecure (fun s => randomIVStreamFixed (ℓ s) (L s) (gen s) (ks s)) R := by
  intro h
  have hA := h
    (fun s => bitFlipAdversaryFixed (ℓ s) (L s) ⟨List.replicate (L s) false, List.length_replicate⟩
      ⟨List.replicate (L s) true, List.length_replicate⟩ (PMF.pure (Classical.arbitrary (R s))))
    ⟨1, fun s => by simpa using queryBounded_bitFlipAdversaryFixed (ℓ s) (L s) _ _ _⟩
  refine not_negligibleAdv_const (by norm_num : (0 : ℝ) < 1 / 2) (hA.mono fun s => ?_)
  exact (ccaAdvantage_bitFlipAdversaryFixed (ks s) (gen s)
    (replicate_false_ne_replicate_true (hL s)) _).ge

/-! ### The main theorem -/

/-- **Malleability of random-IV stream encryption.** Let `n` be an IV length, `gen` a key
distribution on a type `K`, and `ks` a keystream function, giving an `ℓ`-bit keystream `ks k iv ℓ`
for each key `k`, `n`-bit IV `iv` and length `ℓ`. The private-key encryption scheme
`randomIVStream n gen ks` on bit strings (lists of booleans of any length) encrypts a message `m`
under the key `k` as `ivStreamEnc ks k iv m = iv ‖ (ks k iv |m| ⊕ m)` for a uniform `n`-bit IV
`iv`, where `a ⊕ b` is the bitwise exclusive or `List.zipWith xor a b`, as long as the shorter of
`a` and `b`. It decrypts a ciphertext of at least `n` bits by XORing the rest of it with the
keystream of the same length that its first `n` bits give, and fails on shorter ciphertexts. The
transformation `maskBody n` keeps the first `n` bits of a ciphertext, the IV, and XORs a mask `Δ`
into the rest. Then:

* for every key `k`, IV `iv`, message `m` and mask `Δ` with `|Δ| ≥ |m|`, `maskBody n` sends the
  ciphertext `ivStreamEnc ks k iv m` to `ivStreamEnc ks k iv (m ⊕ Δ)`, the encryption of `m ⊕ Δ`
  (`m` XORed with the first `|m|` bits of `Δ`) under the same key and IV, which decrypts to
  `m ⊕ Δ`;
* `maskBody n`, a function of the ciphertext and the mask alone, which involves neither the key
  nor the keystream function, is computable in polynomial time (`IsPolyTime`, for the canonical
  bitstring encodings of pairs and lists);
* an explicit chosen-ciphertext attack: for any two distinct messages `m₀` and `m₁` of equal
  length, the adversary `bitFlipAdversary n m₀ m₁` with trivial coins, which challenges with
  `(m₀, m₁)`, asks for the decryption of the challenge ciphertext with `maskBody n` flipping the
  first bit of its body, flips that bit back in the answer and outputs whether it got `m₁`, makes
  at most one oracle query and wins the CCA indistinguishability experiment `ccaGame` with
  probability `1`, so that its advantage `ccaAdvantage` is `1/2`.

Source: J. Katz and M. Yung, Unforgeable Encryption and Chosen Ciphertext Secure Modes of
Operation, Fast Software Encryption (FSE 2000), LNCS 1978, Springer, 2001, pp. 284–299, Sections 2
and 3.3.

Source: D. Boneh and V. Shoup, A Graduate Course in Applied Cryptography, version 0.6, 2023,
Sections 3.3.2 and 9.2.1. -/
theorem randomIVStream_malleable {K : Type} (n : ℕ) (gen : PMF K)
    (ks : K → List.Vector Bool n → (ℓ : ℕ) → List.Vector Bool ℓ) :
    (∀ (k : K) (iv : List.Vector Bool n) (m Δ : List Bool), m.length ≤ Δ.length →
      maskBody n (ivStreamEnc ks k iv m, Δ) = ivStreamEnc ks k iv (List.zipWith xor m Δ) ∧
      (randomIVStream n gen ks).dec k (maskBody n (ivStreamEnc ks k iv m, Δ)) =
        some (List.zipWith xor m Δ)) ∧
    IsPolyTime (maskBody n) ∧
    ∀ m₀ m₁ : List Bool, m₀.length = m₁.length → m₀ ≠ m₁ →
      (bitFlipAdversary n m₀ m₁ (PMF.pure ())).QueryBounded 1 ∧
      ccaGame (randomIVStream n gen ks) (bitFlipAdversary n m₀ m₁ (PMF.pure ())) =
        PMF.pure true ∧
      ccaAdvantage (randomIVStream n gen ks) (bitFlipAdversary n m₀ m₁ (PMF.pure ())) = 1 / 2 :=
  ⟨fun k iv m Δ h => ⟨maskBody_ivStreamEnc ks k iv m Δ h, by
      rw [maskBody_ivStreamEnc ks k iv m Δ h, dec_ivStreamEnc]⟩,
    isPolyTime_maskBody n,
    fun _ _ hlen hne => ⟨queryBounded_bitFlipAdversary n _ _ _,
      ccaGame_bitFlipAdversary ks gen hlen hne _, ccaAdvantage_bitFlipAdversary ks gen hlen hne _⟩⟩

end Cslib.Crypto.Modes
