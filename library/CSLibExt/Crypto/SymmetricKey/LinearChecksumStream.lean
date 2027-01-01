/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Crypto.Framework.PlaintextIntegrity
public import CSLibExt.Crypto.Hash.HMAC
public import CSLibExt.Crypto.SymmetricKey.RandomIVStream

/-!
# A stream cipher with a linear checksum has no ciphertext integrity

`checksumStream n L c gen ks chk` encrypts an `L`-bit message `m` with the random-IV stream
encryption of `CSLibExt.Crypto.SymmetricKey.RandomIVStream` applied to `m ‖ chk(m)`, where
`chk` maps `L`-bit messages to `c`-bit checksums: the ciphertext is `iv ‖ (ks k iv ⊕ (m ‖ chk(m)))`
for a uniform `n`-bit IV `iv`. Decryption removes the keystream and accepts exactly when the result
has the form `m ‖ chk(m)`, returning `m`. The keystream function `ks` and the key distribution
`gen` are arbitrary.

When `chk` is linear over `𝔽₂` (`IsXorLinear`), for instance a CRC,
`maskBody_checksumStream` shows that XORing `Δ ‖ chk(Δ)` into the body of a ciphertext of `m`
gives the ciphertext of `m ⊕ Δ` under the same key and IV, which decrypts to `m ⊕ Δ`. The
one-query forger `checksumForger` that does this to the answer to its query `m` wins the
plaintext-integrity experiment `ptxtGame` and the ciphertext-integrity experiment `ctxtGame`
with probability one whenever `m ⊕ Δ ≠ m` (`ptxtGame_checksumForger`, `ctxtGame_checksumForger`).
`linearChecksumStream_no_integrity` collects these facts, for families of such schemes indexed by a
security parameter, with their asymptotic consequence: no such family has plaintext integrity
(`plaintextIntegrity`) for an efficiency class that admits the forger family, and that forger
family has a non-negligible ciphertext-forgery advantage (`ctxtAdvantage`). The framework has no
named asymptotic ciphertext-integrity predicate, so the latter is how the failure of ciphertext
integrity is stated.

## References

* N. Borisov, I. Goldberg and D. Wagner, *Intercepting Mobile Communications: The Insecurity of
  802.11*, Proceedings of the Seventh Annual International Conference on Mobile Computing and
  Networking (MobiCom 2001), ACM, 2001, Section 4.1 (not read; unverified).
-/

@[expose] public section

namespace Cslib.Crypto.Modes

open Cslib.Crypto.Framework
open Cslib.Crypto.HMAC (xorBlock)

/-! ### Linear checksums -/

-- The bitwise exclusive or of two bit vectors, as a list.
private theorem toList_xorBlock {L : ℕ} (a b : List.Vector Bool L) :
    (xorBlock a b).toList = List.zipWith xor a.toList b.toList := by
  rcases a with ⟨a, ha⟩
  rcases b with ⟨b, hb⟩
  rfl

/-- **Linearity over `𝔽₂`.** A map `chk` from `L`-bit vectors to `c`-bit vectors is linear over
`𝔽₂` when `chk(a ⊕ b) = chk(a) ⊕ chk(b)` for all `a` and `b`, where `⊕` is the bitwise exclusive
or `Cslib.Crypto.HMAC.xorBlock`; a CRC is an example. -/
def IsXorLinear {L c : ℕ} (chk : List.Vector Bool L → List.Vector Bool c) : Prop :=
  ∀ a b, chk (xorBlock a b) = xorBlock (chk a) (chk b)

/-! ### The scheme and the forger -/

section Scheme

variable {K : Type} {n L c : ℕ}

variable (n L c) in
/-- **Stream encryption with a checksum.** For an IV length `n`, a key distribution `gen`, a
keystream function `ks` and a checksum `chk` from `L`-bit messages to `c`-bit checksums, the
scheme encrypts an `L`-bit message `m` under the key `k` as `iv ‖ (ks k iv ⊕ (m ‖ chk(m)))` for a
uniform `n`-bit IV `iv` (the encryption of `m ‖ chk(m)` by `randomIVStream`). It decrypts a
ciphertext with `randomIVStream`, and accepts the result `x` exactly when its first `L` bits `m`
satisfy `chk(m) = x'`, where `x'` is the rest of `x`; it then returns `m`. -/
noncomputable def checksumStream (gen : PMF K)
    (ks : K → List.Vector Bool n → (ℓ : ℕ) → List.Vector Bool ℓ)
    (chk : List.Vector Bool L → List.Vector Bool c) :
    SymmEncScheme (List.Vector Bool L) K (List Bool) where
  gen := gen
  enc k m := (randomIVStream n gen ks).enc k (m.toList ++ (chk m).toList)
  dec k x := ((randomIVStream n gen ks).dec k x).bind fun y =>
    if h : (y.take L).length = L then
      if (chk ⟨y.take L, h⟩).toList = y.drop L then some ⟨y.take L, h⟩ else none
    else none

/-- **The checksum-forging attack.** The ciphertext forger with coins `coins`, which it ignores:
it asks for an encryption `x` of the message `m` and outputs `x` with `Δ ‖ chk(Δ)` XORed into its
body (`maskBody n`), keeping the IV. -/
def checksumForger (n : ℕ) (chk : List.Vector Bool L → List.Vector Bool c)
    (m Δ : List.Vector Bool L) {R : Type} (coins : PMF R) :
    CtxtForger (List.Vector Bool L) (List Bool) R where
  coins := coins
  forge _ := .liftBind m fun x => .pure (maskBody n (x, Δ.toList ++ (chk Δ).toList))

variable (gen : PMF K) (ks : K → List.Vector Bool n → (ℓ : ℕ) → List.Vector Bool ℓ)
  (chk : List.Vector Bool L → List.Vector Bool c)

/-- Decryption inverts encryption: the ciphertext of `m` under the IV `iv` decrypts to `m`. -/
theorem dec_checksumStream_ivStreamEnc (k : K) (iv : List.Vector Bool n)
    (m : List.Vector Bool L) :
    (checksumStream n L c gen ks chk).dec k (ivStreamEnc ks k iv (m.toList ++ (chk m).toList)) =
      some m := by
  have ht : (m.toList ++ (chk m).toList).take L = m.toList :=
    List.take_left' (List.Vector.toList_length m)
  have hd : (m.toList ++ (chk m).toList).drop L = (chk m).toList :=
    List.drop_left' (List.Vector.toList_length m)
  have hlen : ((m.toList ++ (chk m).toList).take L).length = L := by
    rw [ht, List.Vector.toList_length]
  change ((randomIVStream n gen ks).dec k _).bind _ = _
  rw [dec_ivStreamEnc, Option.bind_some]
  split_ifs with h
  · exact congrArg some (Subtype.ext ht)
  · refine (h ?_).elim
    rw [show (⟨_, hlen⟩ : List.Vector Bool L) = m from Subtype.ext ht, hd]

/-- Every encryption of `m` decrypts to `m`. -/
theorem correct_checksumStream : (checksumStream n L c gen ks chk).Correct := by
  intro k _ m x hx
  obtain ⟨iv, -, rfl⟩ := (PMF.mem_support_map_iff _ _ _).1 hx
  exact dec_checksumStream_ivStreamEnc gen ks chk k iv m

/-- XORing `Δ ‖ chk(Δ)` into the body of the ciphertext of `m ‖ chk(m)` under a linear checksum
gives the ciphertext of `(m ⊕ Δ) ‖ chk(m ⊕ Δ)` under the same key and IV. -/
theorem maskBody_checksumStream (hchk : IsXorLinear chk) (k : K) (iv : List.Vector Bool n)
    (m Δ : List.Vector Bool L) :
    maskBody n (ivStreamEnc ks k iv (m.toList ++ (chk m).toList), Δ.toList ++ (chk Δ).toList) =
      ivStreamEnc ks k iv ((xorBlock m Δ).toList ++ (chk (xorBlock m Δ)).toList) := by
  rw [maskBody_ivStreamEnc ks k iv _ _ (by simp), List.zipWith_append (by simp), hchk,
    toList_xorBlock, toList_xorBlock]

/-- Under a linear checksum, XORing `Δ ‖ chk(Δ)` into the body of the ciphertext of `m ‖ chk(m)`
under the key `k` and the IV `iv` gives a ciphertext that decrypts to `m ⊕ Δ`. -/
theorem dec_checksumStream_maskBody (hchk : IsXorLinear chk) (k : K) (iv : List.Vector Bool n)
    (m Δ : List.Vector Bool L) :
    (checksumStream n L c gen ks chk).dec k
        (maskBody n (ivStreamEnc ks k iv (m.toList ++ (chk m).toList),
          Δ.toList ++ (chk Δ).toList)) =
      some (xorBlock m Δ) := by
  rw [maskBody_checksumStream ks chk hchk, dec_checksumStream_ivStreamEnc]

/-- The checksum forger makes at most one encryption query. -/
theorem queryBounded_checksumForger (m Δ : List.Vector Bool L) {R : Type} (coins : PMF R) :
    (checksumForger n chk m Δ coins).QueryBounded 1 :=
  fun _ _ => trivial

-- The run of the checksum forger against the encryption oracle, with its transcript.
private theorem evalLog_checksumForger (k : K) (m Δ : List.Vector Bool L) {R : Type}
    (coins : PMF R) (r : R) :
    OracleComp.evalLog ((checksumStream n L c gen ks chk).enc k)
        ((checksumForger n chk m Δ coins).forge r) =
      (Cslib.Probability.PMF.uniformOfFintype (List.Vector Bool n)).map fun iv =>
        (maskBody n (ivStreamEnc ks k iv (m.toList ++ (chk m).toList),
            Δ.toList ++ (chk Δ).toList),
          [(m, ivStreamEnc ks k iv (m.toList ++ (chk m).toList))]) := by
  change (((checksumStream n L c gen ks chk).enc k m).bind fun y =>
      (PMF.pure (maskBody n (y, Δ.toList ++ (chk Δ).toList),
        ([] : List (List.Vector Bool L × List Bool)))).map
        fun p => (p.1, (m, y) :: p.2)) = _
  simp only [PMF.pure_map]
  change ((Cslib.Probability.PMF.uniformOfFintype (List.Vector Bool n)).map
      fun iv => ivStreamEnc ks k iv (m.toList ++ (chk m).toList)).bind _ = _
  rw [PMF.bind_map]
  rfl

private theorem map_fun_const {α : Type} (p : PMF α) (b : Bool) :
    p.map (fun _ => b) = PMF.pure b :=
  PMF.map_const p b

/-- **The checksum forger breaks plaintext integrity.** Under a linear checksum, if `m ⊕ Δ ≠ m`,
the checksum forger wins the plaintext-integrity experiment with probability one. -/
theorem ptxtGame_checksumForger (hchk : IsXorLinear chk) {m Δ : List.Vector Bool L}
    (hΔ : xorBlock m Δ ≠ m) {R : Type} (coins : PMF R) :
    ptxtGame (checksumStream n L c gen ks chk) (checksumForger n chk m Δ coins) =
      PMF.pure true := by
  simp only [ptxtGame, evalLog_checksumForger, PMF.map_comp, Function.comp_def,
    dec_checksumStream_maskBody gen ks chk hchk, List.map_cons, List.map_nil,
    List.mem_singleton, hΔ, not_false_eq_true, decide_true, map_fun_const, PMF.bind_const]

/-- **The checksum forger breaks ciphertext integrity.** Under a linear checksum, if
`m ⊕ Δ ≠ m`, the checksum forger wins the ciphertext-integrity experiment with probability
one. -/
theorem ctxtGame_checksumForger (hchk : IsXorLinear chk) {m Δ : List.Vector Bool L}
    (hΔ : xorBlock m Δ ≠ m) {R : Type} (coins : PMF R) :
    ctxtGame (checksumStream n L c gen ks chk) (checksumForger n chk m Δ coins) =
      PMF.pure true := by
  have hne : ∀ (k : K) (iv : List.Vector Bool n),
      maskBody n (ivStreamEnc ks k iv (m.toList ++ (chk m).toList),
          Δ.toList ++ (chk Δ).toList) ≠
        ivStreamEnc ks k iv (m.toList ++ (chk m).toList) := by
    intro k iv h
    have h' := congrArg ((checksumStream n L c gen ks chk).dec k) h
    rw [dec_checksumStream_maskBody gen ks chk hchk, dec_checksumStream_ivStreamEnc] at h'
    exact hΔ (Option.some.inj h')
  simp only [ctxtGame, evalLog_checksumForger, PMF.map_comp, Function.comp_def,
    dec_checksumStream_maskBody gen ks chk hchk, Option.isSome_some, Bool.true_and,
    List.map_cons, List.map_nil, List.mem_singleton, hne, not_false_eq_true, decide_true,
    map_fun_const, PMF.bind_const]

end Scheme

/-! ### The main theorem -/

-- The asymptotic consequence for families of schemes and forgers.
private theorem not_integrity_checksumStream {K : ℕ → Type} (ℓ L c : ℕ → ℕ)
    (gen : (s : ℕ) → PMF (K s))
    (ks : (s : ℕ) → K s → List.Vector Bool (ℓ s) → (j : ℕ) → List.Vector Bool j)
    (chk : (s : ℕ) → List.Vector Bool (L s) → List.Vector Bool (c s))
    (hchk : ∀ s, IsXorLinear (chk s)) (m Δ : (s : ℕ) → List.Vector Bool (L s))
    (hΔ : ∀ s, xorBlock (m s) (Δ s) ≠ m s) (R : ℕ → Type) (coins : (s : ℕ) → PMF (R s))
    (Efficient : (R : ℕ → Type) →
      ((s : ℕ) → CtxtForger (List.Vector Bool (L s)) (List Bool) (R s)) → Prop)
    (hA : Efficient R fun s => checksumForger (ℓ s) (chk s) (m s) (Δ s) (coins s)) :
    ¬ (plaintextIntegrity Efficient).1
        (fun s => checksumStream (ℓ s) (L s) (c s) (gen s) (ks s) (chk s)) ∧
    ¬ NegligibleAdv fun s => ctxtAdvantage
        (checksumStream (ℓ s) (L s) (c s) (gen s) (ks s) (chk s))
        (checksumForger (ℓ s) (chk s) (m s) (Δ s) (coins s)) := by
  refine ⟨fun h => ?_, fun h => ?_⟩
  · have hneg := ((plaintextIntegrity Efficient).2 _).1 h R _ hA
    refine not_negligibleAdv_const (by norm_num : (0 : ℝ) < 1) (hneg.mono fun s => ?_)
    rw [ptxtGame_checksumForger (gen s) (ks s) (chk s) (hchk s) (hΔ s), winProb_pure]
    norm_num
  · refine not_negligibleAdv_const (by norm_num : (0 : ℝ) < 1) (h.mono fun s => ?_)
    rw [ctxtAdvantage, ctxtGame_checksumForger (gen s) (ks s) (chk s) (hchk s) (hΔ s),
      winProb_pure]
    norm_num

/-- **A stream cipher with a linear checksum has no ciphertext integrity.** Consider a family of
schemes indexed by a security parameter `s`, each given by an IV length `ℓ s`, a key distribution
`gen s` on a type `K s`, a keystream function `ks s`, giving a `j`-bit keystream `ks s k iv j` for
each key `k`, `ℓ s`-bit IV `iv` and length `j`, and a map `chk s` from `L s`-bit messages to
`c s`-bit checksums that is linear over `𝔽₂`: `chk s (a ⊕ b) = chk s a ⊕ chk s b`
(`IsXorLinear`). The scheme `checksumStream (ℓ s) (L s) (c s) (gen s) (ks s) (chk s)` encrypts an
`L s`-bit message `m` as `iv ‖ (ks s k iv ⊕ (m ‖ chk s m))` for a uniform `ℓ s`-bit IV, and
decryption accepts exactly the ciphertexts whose decrypted body has the form `m ‖ chk s m`. A
single scheme is the case of a constant family. Then:

* for every `s`, key `k`, IV `iv` and messages `m` and `Δ`, XORing `Δ ‖ chk s Δ` into the body of
  the ciphertext of `m` under `k` and `iv` (`maskBody`) gives the ciphertext of `m ⊕ Δ` under `k`
  and `iv`, which decrypts to `m ⊕ Δ`;
* for every `s` and messages `m` and `Δ` with `m ⊕ Δ ≠ m`, the forger `checksumForger`, which asks
  for an encryption of `m` and outputs the answer with `Δ ‖ chk s Δ` XORed into its body, makes
  at most one encryption query and wins both the plaintext-integrity experiment `ptxtGame` and
  the ciphertext-integrity experiment `ctxtGame` with probability one, whatever its coin
  distribution;
* for all message families `m s`, `Δ s` with `m s ⊕ Δ s ≠ m s`, all coin distributions `coins s`
  on types `R s`, and every class `Efficient` of ciphertext-forger families that contains the
  family of these forgers, the scheme family does not have plaintext integrity
  (`plaintextIntegrity Efficient`), and the forger family's ciphertext-forgery advantage
  `ctxtAdvantage` is not negligible.

All of this holds whatever the keystream functions and the key distributions. "No ciphertext
integrity" means the last conclusion: the framework defines no asymptotic ciphertext-integrity
predicate, so the statement uses the non-negligible `ctxtAdvantage` of an admitted forger family,
together with `plaintextIntegrity`, and no other notion.

Source: N. Borisov, I. Goldberg and D. Wagner, *Intercepting Mobile Communications: The
Insecurity of 802.11*, Proceedings of the Seventh Annual International Conference on Mobile
Computing and Networking (MobiCom 2001), ACM, 2001, Section 4.1 (not read; unverified). -/
theorem linearChecksumStream_no_integrity {K : ℕ → Type} (ℓ L c : ℕ → ℕ)
    (gen : (s : ℕ) → PMF (K s))
    (ks : (s : ℕ) → K s → List.Vector Bool (ℓ s) → (j : ℕ) → List.Vector Bool j)
    (chk : (s : ℕ) → List.Vector Bool (L s) → List.Vector Bool (c s))
    (hchk : ∀ s, IsXorLinear (chk s)) :
    (∀ (s : ℕ) (k : K s) (iv : List.Vector Bool (ℓ s)) (m Δ : List.Vector Bool (L s)),
      maskBody (ℓ s) (ivStreamEnc (ks s) k iv (m.toList ++ (chk s m).toList),
          Δ.toList ++ (chk s Δ).toList) =
        ivStreamEnc (ks s) k iv ((xorBlock m Δ).toList ++ (chk s (xorBlock m Δ)).toList) ∧
      (checksumStream (ℓ s) (L s) (c s) (gen s) (ks s) (chk s)).dec k
          (maskBody (ℓ s) (ivStreamEnc (ks s) k iv (m.toList ++ (chk s m).toList),
            Δ.toList ++ (chk s Δ).toList)) =
        some (xorBlock m Δ)) ∧
    (∀ (s : ℕ) (m Δ : List.Vector Bool (L s)), xorBlock m Δ ≠ m → ∀ {R : Type} (coins : PMF R),
      (checksumForger (ℓ s) (chk s) m Δ coins).QueryBounded 1 ∧
      ptxtGame (checksumStream (ℓ s) (L s) (c s) (gen s) (ks s) (chk s))
          (checksumForger (ℓ s) (chk s) m Δ coins) = PMF.pure true ∧
      ctxtGame (checksumStream (ℓ s) (L s) (c s) (gen s) (ks s) (chk s))
          (checksumForger (ℓ s) (chk s) m Δ coins) = PMF.pure true) ∧
    ∀ (m Δ : (s : ℕ) → List.Vector Bool (L s)), (∀ s, xorBlock (m s) (Δ s) ≠ m s) →
      ∀ (R : ℕ → Type) (coins : (s : ℕ) → PMF (R s))
        (Efficient : (R : ℕ → Type) →
          ((s : ℕ) → CtxtForger (List.Vector Bool (L s)) (List Bool) (R s)) → Prop),
        Efficient R (fun s => checksumForger (ℓ s) (chk s) (m s) (Δ s) (coins s)) →
        ¬ (plaintextIntegrity Efficient).1
            (fun s => checksumStream (ℓ s) (L s) (c s) (gen s) (ks s) (chk s)) ∧
        ¬ NegligibleAdv fun s => ctxtAdvantage
            (checksumStream (ℓ s) (L s) (c s) (gen s) (ks s) (chk s))
            (checksumForger (ℓ s) (chk s) (m s) (Δ s) (coins s)) :=
  ⟨fun s k iv m Δ => ⟨maskBody_checksumStream (ks s) (chk s) (hchk s) k iv m Δ,
      dec_checksumStream_maskBody (gen s) (ks s) (chk s) (hchk s) k iv m Δ⟩,
    fun s _ _ hΔ _ coins => ⟨queryBounded_checksumForger (chk s) _ _ coins,
      ptxtGame_checksumForger (gen s) (ks s) (chk s) (hchk s) hΔ coins,
      ctxtGame_checksumForger (gen s) (ks s) (chk s) (hchk s) hΔ coins⟩,
    fun m Δ hΔ R coins Efficient hA =>
      not_integrity_checksumStream ℓ L c gen ks chk hchk m Δ hΔ R coins Efficient hA⟩

end Cslib.Crypto.Modes
