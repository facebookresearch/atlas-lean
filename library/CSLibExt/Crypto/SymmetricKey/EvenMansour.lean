/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Data.Fin.Basic
public import Mathlib.Logic.Equiv.Defs

/-!
# The Even–Mansour cipher

The Even–Mansour cipher turns one public permutation `P` of the `n`-bit strings into a family of
permutations indexed by pairs of `n`-bit keys: `(k₁, k₂)` encrypts `x` to `P (x ⊕ k₁) ⊕ k₂` and
decrypts `y` to `P⁻¹ (y ⊕ k₂) ⊕ k₁`. The single-key variant uses `k₁ = k₂`. Bit strings are
functions `Fin n → Bool`, and `⊕` is the pointwise exclusive or.

`evenMansour P` and `evenMansourSingleKey P` have the type `K → Equiv.Perm X` of the block-cipher
API `Cslib.Crypto.Modes.BlockCipher K X` and of the PRP experiments of
`CSLibExt.Crypto.SymmetricKey.PRP`: encryption is the permutation itself and decryption is its
inverse, so decryption undoes encryption by construction.
`CSLibExt.Crypto.SymmetricKey.EvenMansourUniformFamily` treats families of block lengths. The
security of the cipher when `P` is a random permutation is not treated here.

## Main declarations

* `Cslib.Crypto.EvenMansour.evenMansour`: the cipher with a pair of keys.
* `Cslib.Crypto.EvenMansour.evenMansour_apply`, `Cslib.Crypto.EvenMansour.evenMansour_symm_apply`:
  encryption and decryption of a block.
* `Cslib.Crypto.EvenMansour.evenMansourSingleKey`: the single-key variant.

## References

* S. Even and Y. Mansour, *A Construction of a Cipher from a Single Pseudorandom Permutation*,
  Journal of Cryptology 10(3), 1997 (not read; unverified).
* O. Dunkelman, N. Keller and A. Shamir, *Minimalism in Cryptography: The Even-Mansour Scheme
  Revisited*, Advances in Cryptology (EUROCRYPT 2012), LNCS 7237, 2012 (not read; unverified).
-/

@[expose] public section

namespace Cslib.Crypto.EvenMansour

variable {n : ℕ}

/-- **The Even–Mansour cipher.** Let $n \in \mathbb{N}$, let $P$ be a (public) permutation of
$\{0,1\}^n$, and let $\oplus$ be the bitwise exclusive or. The Even–Mansour cipher built from $P$
sends each key $(k_1, k_2) \in \{0,1\}^n \times \{0,1\}^n$ to the permutation $E_{k_1,k_2}$ of
$\{0,1\}^n$ that encrypts a block $x$ to
$$E_{k_1,k_2}(x) = P(x \oplus k_1) \oplus k_2.$$
Its inverse permutation $D_{k_1,k_2}$ decrypts a block $y$ to
$$D_{k_1,k_2}(y) = P^{-1}(y \oplus k_2) \oplus k_1.$$

Source: S. Even and Y. Mansour, *A Construction of a Cipher from a Single Pseudorandom
Permutation*, Journal of Cryptology 10(3), 1997 (not read; unverified). -/
def evenMansour (P : Equiv.Perm (Fin n → Bool)) (k : (Fin n → Bool) × (Fin n → Bool)) :
    Equiv.Perm (Fin n → Bool) where
  toFun x := fun i => Bool.xor (P (fun j => Bool.xor (x j) (k.1 j)) i) (k.2 i)
  invFun y := fun i => Bool.xor (P.symm (fun j => Bool.xor (y j) (k.2 j)) i) (k.1 i)
  left_inv x := by simp
  right_inv y := by simp

@[simp]
theorem evenMansour_apply (P : Equiv.Perm (Fin n → Bool)) (k₁ k₂ x : Fin n → Bool) :
    evenMansour P (k₁, k₂) x =
      fun i => Bool.xor (P (fun j => Bool.xor (x j) (k₁ j)) i) (k₂ i) :=
  rfl

@[simp]
theorem evenMansour_symm_apply (P : Equiv.Perm (Fin n → Bool)) (k₁ k₂ y : Fin n → Bool) :
    (evenMansour P (k₁, k₂)).symm y =
      fun i => Bool.xor (P.symm (fun j => Bool.xor (y j) (k₂ j)) i) (k₁ i) :=
  rfl

/-- **The single-key Even–Mansour cipher.** Let $n \in \mathbb{N}$ and let $P$ be a (public)
permutation of $\{0,1\}^n$. The single-key variant of the Even–Mansour cipher built from $P$ uses
the key $k \in \{0,1\}^n$ twice, as $k_1 = k_2 = k$: it sends $k$ to the permutation of
$\{0,1\}^n$ that encrypts $x$ to $P(x \oplus k) \oplus k$ and whose inverse decrypts $y$ to
$P^{-1}(y \oplus k) \oplus k$, where $\oplus$ is the bitwise exclusive or.

Source: O. Dunkelman, N. Keller and A. Shamir, *Minimalism in Cryptography: The Even-Mansour
Scheme Revisited*, Advances in Cryptology (EUROCRYPT 2012), LNCS 7237, 2012
(not read; unverified). -/
def evenMansourSingleKey (P : Equiv.Perm (Fin n → Bool)) (k : Fin n → Bool) :
    Equiv.Perm (Fin n → Bool) :=
  evenMansour P (k, k)

@[simp]
theorem evenMansourSingleKey_apply (P : Equiv.Perm (Fin n → Bool)) (k x : Fin n → Bool) :
    evenMansourSingleKey P k x =
      fun i => Bool.xor (P (fun j => Bool.xor (x j) (k j)) i) (k i) :=
  rfl

@[simp]
theorem evenMansourSingleKey_symm_apply (P : Equiv.Perm (Fin n → Bool)) (k y : Fin n → Bool) :
    (evenMansourSingleKey P k).symm y =
      fun i => Bool.xor (P.symm (fun j => Bool.xor (y j) (k j)) i) (k i) :=
  rfl

end Cslib.Crypto.EvenMansour
