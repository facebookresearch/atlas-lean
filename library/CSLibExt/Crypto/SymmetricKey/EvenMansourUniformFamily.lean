/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Crypto.SymmetricKey.BlockCipherUniformFamily
public import CSLibExt.Crypto.SymmetricKey.EvenMansour
import CSLibExt.Computability.Complexity.PolynomialEncoding.Combinators
import CSLibExt.Computability.Complexity.PolynomialEncoding.PolyRawFunProp
import CSLibExt.Computability.Complexity.PolynomialEncoding.ZipXor
import MathlibExt.Computability.TuringMachine.Composition

/-!
# The Even–Mansour cipher as a uniform block cipher

Fix block lengths `b n` and, for every `n`, a public permutation `P n` of the `b n`-bit strings.
The Even–Mansour ciphers of the `P n` form a cipher family in the sense of
`Cslib.Crypto.BlockCipher.CipherFamily`, with `2 b(n)`-bit keys `k₁ ‖ k₂` (`evenMansourFamily`) or,
in the single-key variant, with `b n`-bit keys. When `b` is polynomial-time computable in unary and
one polynomial-time algorithm evaluates all the `P n`, and one all their inverses, both families are
uniform block ciphers (`Cslib.Crypto.BlockCipher.IsUniformBlockCipher`).

A public permutation family is a cipher family with empty keys, so its evaluators are
`UniformEvaluator (fun _ => 0) b`, whose input is the encoding of `(1ⁿ, empty key, block)`.

## Main declarations

* `Cslib.Crypto.EvenMansour.evenMansourFamily`: the two-key cipher on keys `k₁ ‖ k₂`;
  `Cslib.Crypto.EvenMansour.evenMansourFamily_append` evaluates it on the key `k₁ ‖ k₂`.
* `Cslib.Crypto.EvenMansour.isUniformBlockCipher_evenMansourFamily`,
  `Cslib.Crypto.EvenMansour.isUniformBlockCipher_evenMansourSingleKey`: the two-key and the
  single-key family are uniform block ciphers.

## References

* S. Even and Y. Mansour, *A Construction of a Cipher from a Single Pseudorandom Permutation*,
  Journal of Cryptology 10(3), 1997 (not read; unverified).
* O. Dunkelman, N. Keller and A. Shamir, *Minimalism in Cryptography: The Even-Mansour Scheme
  Revisited*, Advances in Cryptology (EUROCRYPT 2012), LNCS 7237, 2012 (not read; unverified).
-/

@[expose] public section

namespace Cslib.Crypto.EvenMansour

open Cslib.Complexity.PolynomialEncoding Cslib.Crypto.BlockCipher

variable {b : ℕ → ℕ}

/-- **The Even–Mansour cipher family.** Let $b : \mathbb{N} \to \mathbb{N}$ and, for every $n$, let
$P_n$ be a (public) permutation of $\{0,1\}^{b(n)}$. For every $n$ and every key
$k \in \{0,1\}^{b(n) + b(n)}$, written $k = k_1 \,\|\, k_2$ with $k_1$ its first $b(n)$ bits and
$k_2$ its last $b(n)$ bits, the family has the permutation
$x \mapsto P_n(x \oplus k_1) \oplus k_2$ of $\{0,1\}^{b(n)}$, the Even–Mansour cipher built from
$P_n$ with key $(k_1, k_2)$, where $\oplus$ is the bitwise exclusive or.

Source: S. Even and Y. Mansour, *A Construction of a Cipher from a Single Pseudorandom
Permutation*, Journal of Cryptology 10(3), 1997 (not read; unverified); the encoding of the key
pair as one string is chosen here. -/
def evenMansourFamily (P : (n : ℕ) → Equiv.Perm (Fin (b n) → Bool)) :
    CipherFamily (fun n => b n + b n) b :=
  fun n k => evenMansour (P n) (fun i => k (i.castAdd (b n)), fun i => k (i.natAdd (b n)))

@[simp]
theorem evenMansourFamily_append (P : (n : ℕ) → Equiv.Perm (Fin (b n) → Bool)) (n : ℕ)
    (k₁ k₂ : Fin (b n) → Bool) :
    evenMansourFamily P n (Fin.append k₁ k₂) = evenMansour (P n) (k₁, k₂) :=
  congrArg (evenMansour (P n)) <|
    Prod.ext (funext (Fin.append_left k₁ k₂)) (funext (Fin.append_right k₁ k₂))

-- Bitwise exclusive or of tabulated bit strings.
private theorem zipWith_xor_ofFn {m : ℕ} (x y : Fin m → Bool) :
    List.zipWith Bool.xor (List.ofFn x) (List.ofFn y) = List.ofFn fun i => Bool.xor (x i) (y i) :=
  List.ext_getElem (by simp) (by simp)

-- The input of a uniform evaluator: the security parameter in unary, the key and the block.
private abbrev Input := List Bool × List Bool × List Bool

-- If `f n` maps blocks to blocks and has a uniform polynomial-time evaluator, and `u` and `v` are
-- whitening keys that raw polynomial-time maps read off the encoded input, then
-- `x ↦ f n (x ⊕ u n k) ⊕ v n k` has a uniform polynomial-time evaluator.
private theorem uniformEvaluator_whiten {κ : ℕ → ℕ}
    {f : (n : ℕ) → (Fin (b n) → Bool) → (Fin (b n) → Bool)}
    (hf : UniformEvaluator (fun _ => 0) b fun n _ => f n)
    {u v : (n : ℕ) → (Fin (κ n) → Bool) → (Fin (b n) → Bool)} {U V : Input → List Bool}
    (hU : PolyRaw U) (hV : PolyRaw V)
    (hu : ∀ n k (x : Fin (b n) → Bool),
      U (List.replicate n true, List.ofFn k, List.ofFn x) = List.ofFn (u n k))
    (hv : ∀ n k (x : Fin (b n) → Bool),
      V (List.replicate n true, List.ofFn k, List.ofFn x) = List.ofFn (v n k)) :
    UniformEvaluator κ b fun n k x i =>
      Bool.xor (f n (fun j => Bool.xor (x j) (u n k j)) i) (v n k i) := by
  obtain ⟨F, hF, hFe⟩ := hf
  have hxor : PolyRaw fun p : List Bool × List Bool => List.zipWith Bool.xor p.1 p.2 :=
    .of_bitsPair ZipXor.isPolyTime_zipWith_xor
  -- The input of `F`: the parameter, the empty key and the whitened block.
  obtain ⟨A, hA, hAe⟩ : PolyRaw fun t : Input =>
      (t.1, ([] : List Bool), List.zipWith Bool.xor t.2.2 (U t)) :=
    .pair .fst (.pair (.const []) (.comp (.pair (.comp .snd .snd) hU) hxor))
  obtain ⟨B, hB, hBe⟩ := hV
  refine ⟨_, (isPolyTime_pair (hA.comp hF) (hB.comp isPolyTime_unframeBits)).comp
    ZipXor.isPolyTime_zipWith_xor, fun n k x => ?_⟩
  have hF' := hFe n Fin.elim0 fun j => Bool.xor (x j) (u n k j)
  rw [List.ofFn_zero] at hF'
  simp only [Function.comp_apply, hAe, hBe, StreamScan.unframeBits_encode, hu, hv,
    zipWith_xor_ofFn, hF']

-- The first `b n` bits of the key, read off the encoded input.
private theorem polyRaw_take : PolyRaw fun t : Input => t.2.1.take t.2.2.length := by fun_prop

-- The bits of the key after the first `b n`, read off the encoded input.
private theorem polyRaw_drop : PolyRaw fun t : Input => t.2.1.drop t.2.2.length := by fun_prop

private theorem take_ofFn {m : ℕ} (k : Fin (m + m) → Bool) (x : Fin m → Bool) :
    (List.ofFn k).take (List.ofFn x).length = List.ofFn fun i => k (i.castAdd m) := by
  simp [List.ofFn_add, Fin.castAdd]

private theorem drop_ofFn {m : ℕ} (k : Fin (m + m) → Bool) (x : Fin m → Bool) :
    (List.ofFn k).drop (List.ofFn x).length = List.ofFn fun i => k (i.natAdd m) := by
  simp [List.ofFn_add]

variable {P : (n : ℕ) → Equiv.Perm (Fin (b n) → Bool)}

/-- **The Even–Mansour cipher is a uniform block cipher.** Let $b : \mathbb{N} \to \mathbb{N}$ and,
for every $n$, let $P_n$ be a permutation of $\{0,1\}^{b(n)}$. Suppose that $1^{b(n)}$ is computable
from $1^n$ in polynomial time and that two deterministic polynomial-time algorithms compute, for
every $n$ and every $x \in \{0,1\}^{b(n)}$, the block $P_n(x)$ and the block $P_n^{-1}(x)$ from the
encoding of $(1^n, \varepsilon, x)$, where $\varepsilon$ is the empty string, in place of a key.
Then the Even–Mansour cipher family of the $P_n$, with keys
$k = k_1 \,\|\, k_2 \in \{0,1\}^{b(n) + b(n)}$, is a uniform block cipher: its key and block lengths
are computable in unary in polynomial time, and two deterministic polynomial-time algorithms
compute the encryption $P_n(x \oplus k_1) \oplus k_2$ and the decryption
$P_n^{-1}(x \oplus k_2) \oplus k_1$ from the encoding of $(1^n, k, x)$.

Source: derived here for the cipher of S. Even and Y. Mansour, *A Construction of a Cipher from a
Single Pseudorandom Permutation*, Journal of Cryptology 10(3), 1997 (not read; unverified). -/
theorem isUniformBlockCipher_evenMansourFamily (hb : UniformLength b)
    (hP : UniformEvaluator (fun _ => 0) b fun n _ => P n)
    (hP' : UniformEvaluator (fun _ => 0) b fun n _ => (P n).symm) :
    IsUniformBlockCipher (fun n => b n + b n) b (evenMansourFamily P) := by
  refine ⟨?_, hb, ?_, ?_⟩
  · obtain ⟨L, hL, hLe⟩ := hb
    exact ⟨_, StreamScan.polyAppend hL hL, fun n => by rw [hLe, List.replicate_append_replicate]⟩
  · exact uniformEvaluator_whiten hP polyRaw_take polyRaw_drop
      (fun _ k x => take_ofFn k x) fun _ k x => drop_ofFn k x
  · exact uniformEvaluator_whiten hP' polyRaw_drop polyRaw_take
      (fun _ k x => drop_ofFn k x) fun _ k x => take_ofFn k x

/-- **The single-key Even–Mansour cipher is a uniform block cipher.** Let
$b : \mathbb{N} \to \mathbb{N}$ and, for every $n$, let $P_n$ be a permutation of $\{0,1\}^{b(n)}$.
Suppose that $1^{b(n)}$ is computable from $1^n$ in polynomial time and that two deterministic
polynomial-time algorithms compute, for every $n$ and every $x \in \{0,1\}^{b(n)}$, the block
$P_n(x)$ and the block $P_n^{-1}(x)$ from the encoding of $(1^n, \varepsilon, x)$, where
$\varepsilon$ is the empty string, in place of a key. Then the family of the single-key Even–Mansour
ciphers of the $P_n$, with keys $k \in \{0,1\}^{b(n)}$, is a uniform block cipher: its key and block
length $b(n)$ is computable in unary in polynomial time, and two deterministic polynomial-time
algorithms compute the encryption $P_n(x \oplus k) \oplus k$ and the decryption
$P_n^{-1}(x \oplus k) \oplus k$ from the encoding of $(1^n, k, x)$.

Source: derived here for the cipher of O. Dunkelman, N. Keller and A. Shamir, *Minimalism in
Cryptography: The Even-Mansour Scheme Revisited*, Advances in Cryptology (EUROCRYPT 2012), LNCS
7237, 2012 (not read; unverified). -/
theorem isUniformBlockCipher_evenMansourSingleKey (hb : UniformLength b)
    (hP : UniformEvaluator (fun _ => 0) b fun n _ => P n)
    (hP' : UniformEvaluator (fun _ => 0) b fun n _ => (P n).symm) :
    IsUniformBlockCipher b b fun n => evenMansourSingleKey (P n) :=
  have hk : PolyRaw fun t : Input => t.2.1 := .comp .snd .fst
  ⟨hb, hb, uniformEvaluator_whiten hP hk hk (fun _ _ _ => rfl) fun _ _ _ => rfl,
    uniformEvaluator_whiten hP' hk hk (fun _ _ _ => rfl) fun _ _ _ => rfl⟩

end Cslib.Crypto.EvenMansour
