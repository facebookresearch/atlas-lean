/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Crypto.PublicKey.FunctionalEncryption

/-!
# Functional encryption with an injective null function

When the null function `m ↦ F(ε, m)` of a functionality is injective, the only admissible
challenge pairs of the semantic-security experiment have equal messages, so every scheme has
advantage `0` against every adversary. A public-key scheme, viewed as functional encryption for
the identity with the message length as its null function, is correct exactly when the scheme is
correct and the public null key computes the length of every honestly encrypted message.

## Main results

* `Cslib.Crypto.FunctionalEncryption.advantage_semanticSecurityExperiment_eq_zero`: zero
  advantage for an injective null function.
* `Cslib.Crypto.FunctionalEncryption.ofPKE_correct_iff`: correctness of a public-key scheme
  viewed as functional encryption.

## Implementation notes

Main's `Cslib.Crypto.FunctionalEncryption.Scheme` bundles perfect correctness as a field, so the
view of a public-key scheme `S : Cslib.Crypto.Framework.PKEScheme (List α) PK SK C` as functional
encryption is given by its parts, and "is correct" is that field's condition for them. The parts
are: keys `Option Unit`, with the null key `ε = none` and the identity key `some ()`; values
`ℕ ⊕ List α`, with the functionality `ofPKEFunctionality` sending `(none, m)` to `inl |m|` and
`(some (), m)` to `inr m`; setup `S.gen`, the master secret key being the scheme's secret key;
key generation `ofPKEKeygen`, which gives `inl msk` for the identity key and the public null key
`inr ()` for `ε`; encryption `S.enc`; and decryption `ofPKEDec S ℓ`, with `ℓ : C → ℕ` the length
map of the public null key, which reads `inr m` from a successful decryption
`S.dec sk c = some m`, the default `inl 0` from a failed one, and `inl (ℓ c)` under the null key.
This is how the page's view of a public-key scheme as functional encryption for the identity,
with null function `m ↦ |m|`, is encoded here. The zero-advantage theorem is an application of
`Cslib.Crypto.Framework.advantage_self` once the two challenge worlds are shown to be the same
distribution.

## References

* [D. Boneh and V. Shoup, *A Graduate Course in Applied Cryptography* (draft textbook,
  version 0.6, 2023) (not read; unverified)][boneh2023graduate]
-/

@[expose] public section

namespace Cslib.Crypto.FunctionalEncryption

open Framework

/-- **Functional encryption with an injective null function has zero advantage.** Let $F$ be a
functionality on keys $K$ and messages $M$ with null key $\varepsilon$ such that
$m \mapsto F(\varepsilon, m)$ is injective. Then every functional-encryption scheme for $F$,
including the scheme that publishes the message, has semantic-security advantage $0$ against
every two-stage adversary: the probabilities that the semantic-security experiment outputs $1$
when it encrypts the first and when it encrypts the second message of the challenge pair are
equal.

Source: [D. Boneh and V. Shoup, *A Graduate Course in Applied Cryptography* (draft textbook,
version 0.6, 2023) (not read; unverified)][boneh2023graduate], with
`Cslib.Crypto.Framework.advantage_self`. -/
theorem advantage_semanticSecurityExperiment_eq_zero {K M Y PK MSK SK C R : Type*}
    (F : K × M → Y) (ε : K) (hF : Function.Injective fun m => F (ε, m))
    (S : Scheme K M Y PK MSK SK C F) (A : Adversary K M PK SK C R) :
    advantage ((semanticSecurityExperiment F ε S A).1 false)
      ((semanticSecurityExperiment F ε S A).1 true) = 0 := by
  have key : ∀ (kp : PK × MSK)
      (pre : ((M × M) × (C → OracleComp K SK Bool)) × List (K × SK)),
      ((S.enc kp.1 (pick pre.1.1 false)).bind fun c =>
        (OracleComp.evalLog (S.keygen kp.2) (pre.1.2 c)).map fun post =>
          @ite Bool (Valid F ε pre.1.1 (pre.2 ++ post.2)) (Classical.propDecidable _)
            post.1 false) =
      ((S.enc kp.1 (pick pre.1.1 true)).bind fun c =>
        (OracleComp.evalLog (S.keygen kp.2) (pre.1.2 c)).map fun post =>
          @ite Bool (Valid F ε pre.1.1 (pre.2 ++ post.2)) (Classical.propDecidable _)
            post.1 false) := by
    intro kp pre
    by_cases h : pre.1.1.1 = pre.1.1.2
    · rw [pick_false, pick_true, h]
    · have hV : ∀ qs : List (K × SK), ¬Valid F ε pre.1.1 qs := fun qs hv => h (hF hv.1)
      simp only [hV, ite_false, PMF.map, Function.comp_def, PMF.bind_const]
  have heq : (semanticSecurityExperiment F ε S A).1 false =
      (semanticSecurityExperiment F ε S A).1 true := by
    rw [(semanticSecurityExperiment F ε S A).2 false, (semanticSecurityExperiment F ε S A).2 true]
    simp_rw [key]
  rw [heq]
  exact advantage_self _

variable {α PK SK C : Type*}

/-- **The identity functionality with the message length as null function.** For messages that
are finite lists over a type $\alpha$, keys in $\{\mathrm{none}\} \cup \{\mathrm{some}()\}$ and
values in $\mathbb{N} \oplus \alpha^*$, the functionality sends $(\mathrm{none}, m)$, the null
key with a message $m$, to the length $|m|$ in the left summand, and $(\mathrm{some}(), m)$, the
identity key with $m$, to $m$ itself in the right summand.

Source: derived here. -/
def ofPKEFunctionality : Option Unit × List α → ℕ ⊕ List α
  | (none, m) => .inl m.length
  | (some _, m) => .inr m

/-- **Key generation of a public-key scheme viewed as functional encryption.** For a secret key
$\mathit{msk}$ of a public-key scheme, used as the master secret key, the functional key of the
identity key $\mathrm{some}()$ is $\mathit{msk}$ itself, in the left summand, and the functional
key of the null key $\mathrm{none}$ is the public null key $()$, in the right summand; both are
returned with probability $1$.

Source: derived here. -/
noncomputable def ofPKEKeygen (msk : SK) : Option Unit → PMF (SK ⊕ Unit)
  | some _ => PMF.pure (.inl msk)
  | none => PMF.pure (.inr ())

/-- **Decryption of a public-key scheme viewed as functional encryption.** Let $S$ be a
public-key scheme with messages the finite lists over $\alpha$ and with decryption
$\mathrm{dec}_S$, and let $\ell$ map ciphertexts to natural numbers, the length map of the public
null key. With a functional key $\mathit{sk}$ in the left summand, a ciphertext $c$ decrypts to
$m$ in the right summand when $\mathrm{dec}_S(\mathit{sk}, c)$ is the message $m$, and to $0$ in
the left summand when $\mathrm{dec}_S(\mathit{sk}, c)$ fails. With the public null key, in the
right summand, $c$ decrypts to $\ell(c)$ in the left summand.

Source: derived here. -/
def ofPKEDec (S : PKEScheme (List α) PK SK C) (ℓ : C → ℕ) : SK ⊕ Unit → C → ℕ ⊕ List α
  | .inl sk, c =>
    match S.dec sk c with
    | some m => .inr m
    | none => .inl 0
  | .inr _, c => .inl (ℓ c)

/-- **A public-key scheme viewed as functional encryption: correctness.** Let $S$ be a public-key
scheme with messages the finite lists over $\alpha$, key generation $\mathrm{gen}_S$, encryption
$\mathrm{enc}_S$ and decryption $\mathrm{dec}_S$, and let $\ell$ map ciphertexts to natural
numbers. View $S$ as functional encryption for the identity with null function $m \mapsto |m|$:
the keys are the null key $\mathrm{none}$ and the identity key $\mathrm{some}()$; the
functionality sends $(\mathrm{none}, m)$ to $|m|$ in the left summand and $(\mathrm{some}(), m)$
to $m$ in the right summand of $\mathbb{N} \oplus \alpha^*$; setup is $\mathrm{gen}_S$, with the
secret key of $S$ as master secret key; the identity key receives that secret key and the null
key receives the public null key; encryption is $\mathrm{enc}_S$; and a ciphertext $c$ decrypts,
under the secret key, to the message $m$ when $\mathrm{dec}_S$ returns $m$ and to $0$ in the left
summand when $\mathrm{dec}_S$ fails, and, under the public null key, to $\ell(c)$ in the left
summand. Perfect correctness of this view (for every pair of keys produced by
$\mathrm{gen}_S$, every key, every functional key it can receive, every message $m$ and every
encryption $c$ of $m$, $c$ decrypts to the functionality's value) holds if and only if $S$ is
perfectly correct and $\ell(c) = |m|$ for every pair of keys produced by $\mathrm{gen}_S$, every
message $m$ and every encryption $c$ of $m$ under the public key.

Source: [D. Boneh and V. Shoup, *A Graduate Course in Applied Cryptography* (draft textbook,
version 0.6, 2023) (not read; unverified)][boneh2023graduate]. -/
theorem ofPKE_correct_iff (S : PKEScheme (List α) PK SK C) (ℓ : C → ℕ) :
    (∀ kp ∈ S.gen.support, ∀ κ, ∀ sk ∈ (ofPKEKeygen kp.2 κ).support, ∀ m,
        ∀ c ∈ (S.enc kp.1 m).support, ofPKEDec S ℓ sk c = ofPKEFunctionality (κ, m)) ↔
      S.Correct ∧ ∀ kp ∈ S.gen.support, ∀ m, ∀ c ∈ (S.enc kp.1 m).support, ℓ c = m.length := by
  constructor
  · intro h
    refine ⟨fun kp hkp m c hc => ?_, fun kp hkp m c hc => ?_⟩
    · have hd := h kp hkp (some ()) (.inl kp.2) (by simp [ofPKEKeygen]) m c hc
      simp only [ofPKEDec, ofPKEFunctionality] at hd
      split at hd
      · next m' hm' => simp_all
      · simp at hd
    · have hd := h kp hkp none (.inr ()) (by simp [ofPKEKeygen]) m c hc
      simpa [ofPKEDec, ofPKEFunctionality] using hd
  · rintro ⟨hS, hℓ⟩ kp hkp κ sk hsk m c hc
    cases κ with
    | none =>
      simp only [ofPKEKeygen, PMF.support_pure, Set.mem_singleton_iff] at hsk
      subst hsk
      simp [ofPKEDec, ofPKEFunctionality, hℓ kp hkp m c hc]
    | some u =>
      simp only [ofPKEKeygen, PMF.support_pure, Set.mem_singleton_iff] at hsk
      subst hsk
      simp [ofPKEDec, ofPKEFunctionality, hS kp hkp m c hc]

end Cslib.Crypto.FunctionalEncryption
