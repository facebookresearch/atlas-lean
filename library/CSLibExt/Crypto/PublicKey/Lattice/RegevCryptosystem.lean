/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Crypto.Framework.Games
public import CSLibExt.Crypto.PublicKey.Assumptions.LWE
public import Mathlib.Data.ZMod.ValMinAbs

/-!
# Regev's LWE public-key cryptosystem

Regev's cryptosystem encrypts single bits under a public key $(A, b)$ made of LWE samples,
$b = As + e$, with a uniform matrix $A \in \mathbb{Z}_p^{m \times n}$, a uniform private key
$s \in \mathbb{Z}_p^n$ and an error vector $e$ drawn from $\chi^m$. A bit $\mu$ is encrypted as
$(r^{\mathsf T} A, r^{\mathsf T} b + \mu \lfloor p/2 \rfloor)$ for a uniform $r \in \{0, 1\}^m$,
and a ciphertext $(u, v)$ decrypts to $0$ when the distance of $v - \langle u, s \rangle$ from $0$
is smaller than its distance from $\lfloor p/2 \rfloor$. The distance of `x : ZMod p` from $0$ is
Mathlib's `(ZMod.valMinAbs x).natAbs`.

## Main definitions

* `regevDecode x`: the bit that a value `x` of `ZMod p` decrypts to.
* `regevScheme n m p χ`: the cryptosystem, as a `Cslib.Crypto.Framework.PKEScheme`.

## References

* [O. Regev, *On lattices, learning with errors, random linear codes, and cryptography*
  (§5)][regev2024lattices]
-/

public section

namespace Cslib.Crypto.PublicKey.Lattice

open Cslib.Crypto.Framework
open Cslib.Crypto.PublicKey.Assumptions (lweErrors)
open Cslib.Probability.PMF (uniformOfFintype)
open scoped Matrix

/-- **Decryption rule of Regev's cryptosystem.** A value `x : ZMod p` decrypts to the bit `false`
($0$) when its distance from $0$ is smaller than its distance from $\lfloor p/2 \rfloor$, that is,
when $|x| < |x - \lfloor p/2 \rfloor|$, and to `true` ($1$) otherwise. Here $|x|$ is
`(ZMod.valMinAbs x).natAbs`: for $p \ge 1$, the representative `x.val` of `x` in
$\{0, 1, \ldots, p - 1\}$ when `x.val` is at most $\lfloor p/2 \rfloor$, and $p$ minus `x.val`
otherwise (`ZMod.valMinAbs_def_pos`).

Source: [O. Regev, *On lattices, learning with errors, random linear codes, and cryptography*
(§5, decryption and the distance $|a|$ of an element of $\mathbb{Z}_p$ from $0$,
p. 32)][regev2024lattices]; the ATLAS roadmap page *Regev's LWE public-key cryptosystem*, for the
comparison of the two distances. -/
def regevDecode {p : ℕ} (x : ZMod p) : Bool :=
  !decide ((ZMod.valMinAbs x).natAbs < (ZMod.valMinAbs (x - ((p / 2 : ℕ) : ZMod p))).natAbs)

/-- **Regev's LWE public-key cryptosystem.** Let $n$ and $m$ be natural numbers, $p \ge 1$, and
$\chi$ a probability distribution on $\mathbb{Z}_p$. Regev's cryptosystem is the public-key
encryption scheme for single bits (`Bool`, with `true` for $1$), with all arithmetic in
$\mathbb{Z}_p$:

* key generation draws a matrix $A \in \mathbb{Z}_p^{m \times n}$, whose rows are the vectors
  $a_1, \ldots, a_m$, and the private key $s \in \mathbb{Z}_p^n$ uniformly and the error
  $e = (e_1, \ldots, e_m)$ from $\chi^m$ (`lweErrors χ m`), all independently, and outputs the
  public key $(A, b)$ with $b = As + e$, that is, $b_i = \langle a_i, s \rangle + e_i$, and the
  private key $s$;
* encryption of a bit $\mu$ under $(A, b)$ draws the indicator vector $r \in \{0, 1\}^m$ of a
  uniformly random subset of $\{1, \ldots, m\}$ and outputs
  $(r^{\mathsf T} A, r^{\mathsf T} b + \mu \lfloor p/2 \rfloor)$;
* decryption of $(u, v)$ with $s$ outputs `regevDecode` of $v - \langle u, s \rangle$, and never
  fails.

Source: [O. Regev, *On lattices, learning with errors, random linear codes, and cryptography*
(§5, the keys, encryption and decryption, pp. 31–32)][regev2024lattices], for $p \ge 2$ and
$m, n \ge 1$; the ATLAS roadmap page *Regev's LWE public-key cryptosystem*, for the matrix form of
the keys and of encryption, which the page credits to C. Peikert, *A decade of lattice
cryptography*, Found. Trends Theor. Comput. Sci. 10(4) (2016), doi:10.1561/0400000074, §5.2.1
(p. 35 of the author's copy dated February 17, 2016) (not read; unverified). -/
noncomputable def regevScheme (n m p : ℕ) [NeZero p] (χ : PMF (ZMod p)) :
    PKEScheme Bool (Matrix (Fin m) (Fin n) (ZMod p) × (Fin m → ZMod p)) (Fin n → ZMod p)
      ((Fin n → ZMod p) × ZMod p) where
  gen := (uniformOfFintype (Matrix (Fin m) (Fin n) (ZMod p) × (Fin n → ZMod p))).bind fun ω =>
    (lweErrors χ m).map fun e => ((ω.1, ω.1 *ᵥ ω.2 + e), ω.2)
  enc pk μ := (uniformOfFintype (Fin m → Bool)).map fun r =>
    ((fun i => if r i then (1 : ZMod p) else 0) ᵥ* pk.1,
      (fun i => if r i then (1 : ZMod p) else 0) ⬝ᵥ pk.2 +
        if μ then ((p / 2 : ℕ) : ZMod p) else 0)
  dec s c := some (regevDecode (c.2 - c.1 ⬝ᵥ s))

/-- **Unfolding the decryption rule.** `regevDecode x` is `false` exactly when
$|x| < |x - \lfloor p/2 \rfloor|$, the distances being `(ZMod.valMinAbs ·).natAbs`.

Source: [O. Regev, *On lattices, learning with errors, random linear codes, and cryptography*
(§5, p. 32)][regev2024lattices]. -/
theorem regevDecode_def {p : ℕ} (x : ZMod p) :
    regevDecode x = !decide ((ZMod.valMinAbs x).natAbs <
      (ZMod.valMinAbs (x - ((p / 2 : ℕ) : ZMod p))).natAbs) := by
  rw [regevDecode]

variable {n m p : ℕ} [NeZero p] (χ : PMF (ZMod p))

/-- **Key generation of Regev's cryptosystem, unfolded.** Key generation draws $(A, s)$ uniformly
and $e$ from $\chi^m$ and outputs the public key $(A, As + e)$ and the private key $s$.

Source: [O. Regev, *On lattices, learning with errors, random linear codes, and cryptography*
(§5, p. 31)][regev2024lattices]; the ATLAS roadmap page *Regev's LWE public-key cryptosystem*,
for the matrix form, which the page credits to C. Peikert, *A decade of lattice cryptography*,
Found. Trends Theor. Comput. Sci. 10(4) (2016), doi:10.1561/0400000074, §5.2.1 (p. 35 of the
author's copy dated February 17, 2016) (not read; unverified). -/
theorem regevScheme_gen :
    (regevScheme n m p χ).gen =
      (uniformOfFintype (Matrix (Fin m) (Fin n) (ZMod p) × (Fin n → ZMod p))).bind fun ω =>
        (lweErrors χ m).map fun e => ((ω.1, ω.1 *ᵥ ω.2 + e), ω.2) := by
  rw [regevScheme]

/-- **Encryption in Regev's cryptosystem, unfolded.** Encryption of $\mu$ under $(A, b)$ draws a
uniform $r \in \{0, 1\}^m$ and outputs
$(r^{\mathsf T} A, r^{\mathsf T} b + \mu \lfloor p/2 \rfloor)$.

Source: [O. Regev, *On lattices, learning with errors, random linear codes, and cryptography*
(§5, p. 32)][regev2024lattices]; the ATLAS roadmap page *Regev's LWE public-key cryptosystem*,
for the matrix form, which the page credits to C. Peikert, *A decade of lattice cryptography*,
Found. Trends Theor. Comput. Sci. 10(4) (2016), doi:10.1561/0400000074, §5.2.1 (p. 35 of the
author's copy dated February 17, 2016) (not read; unverified). -/
theorem regevScheme_enc (pk : Matrix (Fin m) (Fin n) (ZMod p) × (Fin m → ZMod p)) (μ : Bool) :
    (regevScheme n m p χ).enc pk μ = (uniformOfFintype (Fin m → Bool)).map fun r =>
      ((fun i => if r i then (1 : ZMod p) else 0) ᵥ* pk.1,
        (fun i => if r i then (1 : ZMod p) else 0) ⬝ᵥ pk.2 +
          if μ then ((p / 2 : ℕ) : ZMod p) else 0) := by
  rw [regevScheme]

/-- **Decryption in Regev's cryptosystem, unfolded.** Decryption of $(u, v)$ with $s$ outputs
`regevDecode` of $v - \langle u, s \rangle$.

Source: [O. Regev, *On lattices, learning with errors, random linear codes, and cryptography*
(§5, p. 32)][regev2024lattices]. -/
theorem regevScheme_dec (s : Fin n → ZMod p) (c : (Fin n → ZMod p) × ZMod p) :
    (regevScheme n m p χ).dec s c = some (regevDecode (c.2 - c.1 ⬝ᵥ s)) := by
  rw [regevScheme]

end Cslib.Crypto.PublicKey.Lattice
