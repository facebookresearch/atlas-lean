/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Crypto.Protocols.PerfectSecrecy.GroupOneTimePad
public import Mathlib.Data.Fintype.Perm
public import Mathlib.Data.Fintype.Vector
import CSLibExt.Crypto.Protocols.PerfectSecrecy.FiniteUniformCharacterizations
import Mathlib.Data.Set.Finite.List

/-!
# Perfect secrecy of the additive and variable-length one-time pads and of the substitution cipher

Three Shannon ciphers from Boneh and Shoup, Section 2.1 (the additive pad on $\mathbb{Z}_n$ in the
source), each with a uniformly drawn key:

* `additiveOTP G`, the additive one-time pad $E(k, m) = m + k$, $D(k, c) = c - k$ on a finite
  abelian group $G$, is perfectly secret. It is the group one-time pad of `Multiplicative G`
  (`additiveOTP_eq_groupOTP`), so this is `groupOTP_perfectlySecret`.
* `variableLengthOTP L`, which encrypts a bit string of length at most $L$ by exclusive or with
  the matching prefix of an $L$-bit key, is perfectly secret exactly when $L = 0$: for $L > 0$ the
  ciphertext of the empty message is always empty, while that of a one-bit message never is.
* `substitutionCipher α n`, which applies a uniform permutation of a finite alphabet letterwise to
  words of length $n$, is not perfectly secret once the alphabet has two letters $a \ne b$ and
  $n \ge 2$: the ciphertext of $a a \dots$ always has equal first two letters, that of
  $a b \dots$ never.

In the last two, the event gives a ciphertext that some key reaches from the first message and no
key reaches from the second, which the key-count characterization of perfect security
(`EncScheme.uniform_shannon_cipher_characterizations`) rules out. `shannon_cipher_examples`
states the three results together.

## References

* Dan Boneh and Victor Shoup, *A Graduate Course in Applied Cryptography*, version 0.6, 2023,
  Section 2.1: Definition 2.1 and Examples 2.2–2.7.
-/

@[expose] public section

namespace Cslib.Crypto.Protocols.PerfectSecrecy

open Cslib.Probability.PMF

universe u

/-! ### The additive one-time pad -/

section Additive

variable (G : Type u) [AddCommGroup G] [Fintype G]

/-- **The additive one-time pad.** Let $G$ be a finite abelian group, written additively. The
additive one-time pad on $G$ is the private-key encryption scheme with messages, keys and
ciphertexts in $G$ whose key $k$ is drawn uniformly from $G$, which encrypts a message $m$ as
$m + k$, and which decrypts a ciphertext $c$ as $c - k$.

Source: Boneh and Shoup, *A Graduate Course in Applied Cryptography*, version 0.6, Section 2.1,
Example 2.4, which defines the additive one-time pad only on $\{0, \dots, n - 1\}$ with addition
modulo $n$; the key is drawn uniformly as in Definition 2.1. -/
noncomputable def additiveOTP : EncScheme G G G :=
  .ofPure (uniformOfFintype G) (fun k m => m + k) (fun k c => c - k) fun k m => by simp

-- The uniform distribution on `Multiplicative G` is the uniform distribution on `G`.
private theorem uniformOfFintype_multiplicative :
    uniformOfFintype (Multiplicative G) = uniformOfFintype G := by
  ext a
  change uniformOfFintype (Multiplicative G) a = uniformOfFintype G (Multiplicative.toAdd a)
  rw [uniformOfFintype_apply, uniformOfFintype_apply, Fintype.card_multiplicative]

-- The additive one-time pad on `G` is the group one-time pad on `G` written multiplicatively.
theorem additiveOTP_eq_groupOTP : additiveOTP G = groupOTP (Multiplicative G) := by
  unfold additiveOTP groupOTP
  rw [uniformOfFintype_multiplicative]
  congr 1
  · funext k m
    exact add_comm m k
  · funext k c
    exact (neg_add_eq_sub k c).symm

-- The additive one-time pad is perfectly secret, as the group one-time pad is.
theorem additiveOTP_perfectlySecret : (additiveOTP G).PerfectlySecret := by
  rw [additiveOTP_eq_groupOTP]
  exact groupOTP_perfectlySecret (Multiplicative G)

end Additive

/-! ### An event that separates two messages -/

-- If every ciphertext of `m₀` lies in `s` and no ciphertext of `m₁` does, then some key takes
-- `m₀` to a ciphertext that no key takes `m₁` to, which the key-count characterization of
-- perfect security rules out.
private theorem not_perfectlySecret_of_separating_event {M K C : Type u} [Finite M]
    [Fintype K] [Finite C] [Nonempty K] (E : K → M → C) (D : K → C → M)
    (hcorrect : ∀ k, Function.LeftInverse (D k) (E k)) (m₀ m₁ : M) (s : Set C)
    (h₀ : ∀ k, E k m₀ ∈ s) (h₁ : ∀ k, E k m₁ ∉ s) :
    ¬ (EncScheme.ofPure (uniformOfFintype K) E D hcorrect).PerfectlySecret := by
  classical
  intro hsecret
  have := Fintype.ofFinite M
  have := Fintype.ofFinite C
  obtain ⟨k₀⟩ := ‹Nonempty K›
  have hcount := (EncScheme.uniform_shannon_cipher_characterizations E D hcorrect).1.mp
    ((EncScheme.perfectlySecret_iff_ciphertextIndist _).mp hsecret) m₀ m₁ (E k₀ m₀)
  have hkeys : (Finset.univ.filter fun k => E k m₀ = E k₀ m₀).Nonempty := ⟨k₀, by simp⟩
  rw [← Finset.card_pos, hcount, Finset.card_pos] at hkeys
  obtain ⟨k, hk⟩ := hkeys
  exact h₁ k ((Finset.mem_filter.mp hk).2 ▸ h₀ k₀)

/-! ### The variable-length one-time pad -/

section VariableLength

-- `xorPrefix k m` is the exclusive or of the bit string `m` with the first `m.length` bits of
-- the key `k`. It has the length of `m`.
def xorPrefix {L : ℕ} (k : List.Vector Bool L) (m : {m : List Bool // m.length ≤ L}) :
    {m : List Bool // m.length ≤ L} :=
  ⟨List.zipWith xor (k.toList.take m.1.length) m.1, by simp⟩

-- Masking keeps the length of the message.
theorem length_xorPrefix {L : ℕ} (k : List.Vector Bool L) (m : {m : List Bool // m.length ≤ L}) :
    (xorPrefix k m).1.length = m.1.length := by
  simp [xorPrefix, m.2]

-- Masking twice with the same key gives the message back.
theorem xorPrefix_xorPrefix {L : ℕ} (k : List.Vector Bool L) :
    Function.LeftInverse (xorPrefix k) (xorPrefix k) := by
  intro m
  apply Subtype.ext
  apply List.ext_getElem
  · simp [xorPrefix, m.2]
  · intro i _ _
    simp [xorPrefix]

/-- **The variable-length one-time pad.** Let $L$ be a natural number. The variable-length
one-time pad with key length $L$ is the private-key encryption scheme whose messages and
ciphertexts are the bit strings of length at most $L$, the empty string included, and whose keys
are the bit strings of length $L$, the key being drawn uniformly. It encrypts a message $m$ of
length $\ell$ as the bitwise exclusive or of the first $\ell$ bits of the key with $m$, and it
decrypts a ciphertext $c$ of length $\ell$ as the bitwise exclusive or of the first $\ell$ bits of
the key with $c$.

Source: Boneh and Shoup, *A Graduate Course in Applied Cryptography*, version 0.6, Section 2.1,
Example 2.2; the key is drawn uniformly as in Definition 2.1. -/
noncomputable def variableLengthOTP (L : ℕ) :
    EncScheme {m : List Bool // m.length ≤ L} (List.Vector Bool L)
      {c : List Bool // c.length ≤ L} :=
  .ofPure (uniformOfFintype (List.Vector Bool L)) xorPrefix xorPrefix xorPrefix_xorPrefix

-- The variable-length one-time pad is perfectly secret exactly when its key length is zero.
theorem variableLengthOTP_perfectlySecret_iff (L : ℕ) :
    (variableLengthOTP L).PerfectlySecret ↔ L = 0 := by
  constructor
  · intro hsecret
    by_contra hL
    have : Finite {m : List Bool // m.length ≤ L} := (List.finite_length_le Bool L).to_subtype
    refine not_perfectlySecret_of_separating_event xorPrefix xorPrefix xorPrefix_xorPrefix
      ⟨[], by simp⟩ ⟨[false], by simp; omega⟩ {c | c.1.length = 0}
      (fun k => length_xorPrefix k _)
      (fun k h => absurd ((length_xorPrefix k _).symm.trans h) (by simp)) hsecret
  · rintro rfl
    refine (EncScheme.perfectlySecret_iff_ciphertextIndist _).mpr fun m₀ m₁ => ?_
    have hm : m₀ = m₁ := Subtype.ext <| by
      rw [List.length_eq_zero_iff.mp (Nat.le_zero.mp m₀.2),
        List.length_eq_zero_iff.mp (Nat.le_zero.mp m₁.2)]
    rw [hm]

end VariableLength

/-! ### The substitution cipher -/

section Substitution

variable (α : Type u) [Fintype α] [DecidableEq α]

/-- **The substitution cipher.** Let $\Sigma$ be a finite alphabet and $n$ a natural number. The
substitution cipher on words of length $n$ over $\Sigma$ is the private-key encryption scheme
whose messages and ciphertexts are the words $w = (w_0, \dots, w_{n-1})$ of $n$ letters of
$\Sigma$ and whose keys are the permutations of $\Sigma$, the key $k$ being drawn uniformly. It
encrypts a message $m$ letterwise as $(k(m_0), \dots, k(m_{n-1}))$, and it decrypts a ciphertext
$c$ letterwise as $(k^{-1}(c_0), \dots, k^{-1}(c_{n-1}))$.

Source: Boneh and Shoup, *A Graduate Course in Applied Cryptography*, version 0.6, Section 2.1,
Example 2.3; the key is drawn uniformly as in Definition 2.1. -/
noncomputable def substitutionCipher (n : ℕ) : EncScheme (Fin n → α) (Equiv.Perm α) (Fin n → α) :=
  .ofPure (uniformOfFintype (Equiv.Perm α)) (fun k m => k ∘ m) (fun k c => k.symm ∘ c)
    fun k m => by funext i; simp

-- The substitution cipher on words of length at least two over an alphabet of at least two
-- letters is not perfectly secret.
theorem substitutionCipher_not_perfectlySecret [Nontrivial α] (n : ℕ) (hn : 2 ≤ n) :
    ¬ (substitutionCipher α n).PerfectlySecret := by
  obtain ⟨a, b, hab⟩ := exists_pair_ne α
  let i₀ : Fin n := ⟨0, by omega⟩
  let i₁ : Fin n := ⟨1, by omega⟩
  refine not_perfectlySecret_of_separating_event (fun (k : Equiv.Perm α) (m : Fin n → α) => k ∘ m)
    (fun k c => k.symm ∘ c) _ (fun _ => a) (fun i => if i = i₁ then b else a) {c | c i₀ = c i₁}
    (fun k => rfl) (fun k h => hab (k.injective ?_))
  have hi : i₀ ≠ i₁ := by simp [i₀, i₁, Fin.ext_iff]
  simpa [hi] using h

end Substitution

/-- **Perfect secrecy of additive and variable-length one-time pads and substitution ciphers.**
Each cipher below draws its key uniformly, and "perfectly secret" is CSLib's
`EncScheme.PerfectlySecret`: for every distribution of the message and every ciphertext of positive
probability, the conditional distribution of the message given that ciphertext equals the prior.
By `EncScheme.perfectlySecret_iff_ciphertextIndist`, this holds if and only if every message has
the same ciphertext distribution, which is Boneh and Shoup's perfect security.

1. For every finite abelian group $G$, the additive one-time pad on $G$ (`additiveOTP`), which
   encrypts $m$ as $m + k$ and decrypts $c$ as $c - k$, is perfectly secret.
2. For every natural number $L$, the variable-length one-time pad with key length $L$
   (`variableLengthOTP`), which encrypts a bit string of length at most $L$ by exclusive or with
   the matching prefix of an $L$-bit key, is perfectly secret if and only if $L = 0$.
3. For every finite alphabet $\Sigma$ with at least two letters and every $n \ge 2$, the
   substitution cipher on words of length $n$ over $\Sigma$ (`substitutionCipher`), which applies
   a permutation of $\Sigma$ letterwise, is not perfectly secret.

Source: Boneh and Shoup, *A Graduate Course in Applied Cryptography*, version 0.6, Section 2.1.
Definition 2.1 defines perfect security and Examples 2.2–2.4 define the three ciphers, the
additive one-time pad on $\mathbb{Z}_n$ only. Example 2.7 shows that the additive one-time pad on
$\mathbb{Z}_n$ is perfectly secure. Example 2.5 shows, with messages of lengths 1 and 2, that the
variable-length one-time pad is not perfectly secure when $L \ge 2$; the cases $L \le 1$ are not
in the source. Example 2.6 shows that the substitution cipher is not perfectly secure, with a
message whose first two letters are equal and one whose first two letters differ; it leaves
$n \ge 2$ and $|\Sigma| \ge 2$ implicit. -/
theorem shannon_cipher_examples :
    (∀ (G : Type u) [AddCommGroup G] [Fintype G], (additiveOTP G).PerfectlySecret) ∧
    (∀ L : ℕ, (variableLengthOTP L).PerfectlySecret ↔ L = 0) ∧
    ∀ (α : Type u) [Fintype α] [DecidableEq α] [Nontrivial α] (n : ℕ), 2 ≤ n →
      ¬ (substitutionCipher α n).PerfectlySecret :=
  ⟨fun G _ _ => additiveOTP_perfectlySecret G, variableLengthOTP_perfectlySecret_iff,
    fun α _ _ _ n hn => substitutionCipher_not_perfectlySecret α n hn⟩

end Cslib.Crypto.Protocols.PerfectSecrecy
