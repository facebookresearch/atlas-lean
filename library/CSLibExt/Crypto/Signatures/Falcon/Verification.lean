/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.RingTheory.Polynomial.Negacyclic
public import Mathlib.Algebra.Order.Archimedean.Real.Basic
public import Mathlib.Data.ZMod.ValMinAbs
import Mathlib.Data.Int.Lemmas

/-!
# Falcon signature verification

Falcon is a hash-and-sign signature scheme over the ring $R_q = \mathbb{Z}_q[X]/(X^n + 1)$
(`NegacyclicRing (ZMod q) n`). A public key is an element $h \in R_q$, and a signature on a
message $m$ is a salt $r$ together with an encoding of an integer polynomial $s_2$ of degree less
than $n$. After decoding $s_2$, the verifier hashes the concatenation $r \| m$ to a point
$c = H(r \| m) \in R_q$, computes $s_1 = c - s_2 h$ in $R_q$, takes its coefficients in centered
form, and accepts the decoded signature exactly when the squared Euclidean norm
$\lVert (s_1, s_2) \rVert^2$ is at most $\lfloor \beta^2 \rfloor$. This module states that check
for a decoded signature and a hash given as a parameter; decoding and format checks are outside it.

## Main definitions

* `ofIntCoeffs t`: the element of $R_q$ with coefficients $t_0, \dots, t_{n-1} \in \mathbb{Z}$
  reduced modulo $q$.
* `centeredCoeffs a`: the coefficients of $a \in R_q$ as centered integer representatives for
  $q > 0$, and as the integer coefficients themselves for $q = 0$.
* `Verify q n H β h m r s₂`: Falcon's verification check on a decoded signature.

## Main results

* `verify_iff_le_sq`: verification compares the squared norm with $\beta^2$ itself.
* `verify_of_add_mul_eq`: every pair of integer polynomials $(s_1, s_2)$ with
  $s_1 + s_2 h = H(r \| m)$ in $R_q$ and $\lVert (s_1, s_2) \rVert^2 \le \lfloor \beta^2 \rfloor$
  makes $(r, s_2)$ a signature that verification accepts.

## References

* [P.-A. Fouque et al., *Falcon: Fast-Fourier Lattice-based Compact Signatures over NTRU*,
  Specification v1.2 (§2.3.2, pp. 12–13; §3.3, Eq. (3.10), p. 24; §3.4.1, p. 25; §3.4.3,
  Eq. (3.17), p. 27; §3.9.1, Algorithm 10, p. 39; §3.10, Algorithm 16, p. 45; §3.13,
  Table 3.3, p. 51)][fouque2020falcon]
* [C. Gentry, C. Peikert and V. Vaikuntanathan, *Trapdoors for Hard Lattices and New
  Cryptographic Constructions*, STOC 2008][gentry2008trapdoors] (not read; unverified)
-/

@[expose] public section

open Polynomial

namespace Cslib.Crypto.Signatures.Falcon

variable {q n : ℕ} [NeZero n]

/-- **Reduction of an integer polynomial into $R_q$.** For natural numbers $q$ and $n \ge 1$ and
integers $t_0, \dots, t_{n-1}$, `ofIntCoeffs t` is the element $\sum_{i<n} (t_i \bmod q) X^i$ of
$R_q = \mathbb{Z}_q[X]/(X^n + 1)$: the element whose coefficient vector is $(t_i \bmod q)_{i<n}$.
For $q = 0$, $\mathbb{Z}_0 = \mathbb{Z}$ and nothing is reduced.

Source: [P.-A. Fouque et al., *Falcon* (§3.10, Algorithm 16, line 5, p. 45)][fouque2020falcon],
which computes $s_2 h$ in $\mathbb{Z}_q[x]/(\phi)$ for $s_2 \in \mathbb{Z}[x]/(\phi)$. -/
noncomputable def ofIntCoeffs (t : Fin n → ℤ) : NegacyclicRing (ZMod q) n :=
  (NegacyclicRing.coeffEquiv (ZMod q) n).symm fun i => (t i : ZMod q)

/-- **Centered coefficients of an element of $R_q$.** For natural numbers $q$ and $n \ge 1$ and
$a \in R_q = \mathbb{Z}_q[X]/(X^n + 1)$, `centeredCoeffs a` lists, for $i < n$, an integer for the
coefficient of $X^i$ in $a$ (Mathlib's `ZMod.valMinAbs`). For $q > 0$ it is the representative of
that coefficient in $(-q/2, q/2]$, which for odd $q$ is the range
$[\lceil -q/2 \rceil, \lfloor q/2 \rfloor]$. For $q = 0$, where $\mathbb{Z}_0 = \mathbb{Z}$, it is
the integer coefficient itself, unchanged.

Source: [P.-A. Fouque et al., *Falcon* (§3.10, Algorithm 16, line 5, and the paragraph after it,
p. 45)][fouque2020falcon], which normalizes the coefficients of $s_1$ to the range
$\lceil -q/2 \rceil$ to $\lfloor q/2 \rfloor$, with $q = 12289$ odd. The choice of $q/2$ rather
than $-q/2$ for even $q$ is this definition's convention. -/
noncomputable def centeredCoeffs (a : NegacyclicRing (ZMod q) n) : Fin n → ℤ :=
  fun i => (NegacyclicRing.coeffEquiv (ZMod q) n a i).valMinAbs

/-- **Falcon signature verification, after decoding.** Fix natural numbers $q$ and $n \ge 1$,
the ring $R_q = \mathbb{Z}_q[X]/(X^n + 1)$, an alphabet $\alpha$, a hash function
$H : \alpha^* \to R_q$ on finite strings, a real bound $\beta$ and a public key $h \in R_q$. A
signature on a message $m \in \alpha^*$ is a salt $r \in \alpha^*$ together with integers
$s_{2,0}, \dots, s_{2,n-1}$, the coefficients of the integer polynomial
$s_2 = \sum_{i<n} s_{2,i} X^i$. Verification computes $c = H(r \| m)$, with $r \| m$ the
concatenation of $r$ and $m$, and $s_1 = c - s_2 h \in R_q$, with $s_2$ reduced modulo $q$
(`ofIntCoeffs`). It writes $s_{1,i}$ for the integer that `centeredCoeffs` gives for the
coefficient of $X^i$ in $s_1$: for $q > 0$ its representative in $(-q/2, q/2]$, and for $q = 0$
the integer coefficient itself. The predicate holds of $(r, s_2)$ exactly when

$$\lVert (s_1, s_2) \rVert^2 = \sum_{i<n} s_{1,i}^2 + \sum_{i<n} s_{2,i}^2
\le \lfloor \beta^2 \rfloor.$$

Every $q$ is allowed: for $q = 1$ the ring $R_q$ is zero and $s_1 = 0$, and for $q = 0$ it is
$\mathbb{Z}[X]/(X^n + 1)$. Every $n \ge 1$ and every real $\beta$ is allowed; for $\beta = 0$
only $s_1 = 0$ and $s_2 = 0$ are accepted. The salt and the message may have any length, and $h$
is any element of $R_q$.

This is the abstract check that the source's verifier applies after decoding, not the source's
full verifier: decoding the compressed $s_2$, the format checks on the signature string and the
rejection of invalid encodings are outside its scope, and the hash is a parameter. Taking $H$ as a
parameter, $s_2$ as already decoded, and $q$, $n \ge 1$, $\beta$, $h$ and the alphabet as
arbitrary are this definition's choices.

Source claims: In the Falcon specification v1.2, the hash is
HashToPoint, built on SHAKE-256 (§3.7, Algorithm 3, p. 31), the salt is a 320-bit string (§3.9.1,
p. 39), and $s_2$ is decoded from a compressed bit string, invalid encodings being rejected
(§3.10, Algorithm 16, lines 2–4, p. 45). Its public parameters are $\phi = x^n + 1$ with
$n = 2^\kappa$, $q = 12289$ and a bound $\lfloor \beta^2 \rfloor > 0$ (§3.4.1, p. 25), its
public keys are $h = g f^{-1} \bmod (\phi, q)$ for the short secret polynomials $f, g$ of the
private key (§3.4.3, Eq. (3.17), p. 27), and its recommended parameters are $n = 512$ with
$\lfloor \beta^2 \rfloor = 34034726$ and $n = 1024$ with $\lfloor \beta^2 \rfloor = 70265242$
(§3.13, Table 3.3, p. 51). Its signing algorithm (§3.9.1, Algorithm 10, p. 39) hashes $r \| m$ to
$c$ and computes the short pair $(s_1, s_2)$ internally: it uses the secret key to sample it from
a discrete Gaussian over the coset $\{(s_1, s_2) : s_1 + s_2 h = c \bmod q\}$, samples again while
$\lVert (s_1, s_2) \rVert^2 > \lfloor \beta^2 \rfloor$, compresses $s_2$, and samples again,
with the same salt, when compression fails (lines 4–11); it returns the salt $r$ and the encoded
$s_2$. This follows the hash-and-sign framework of Gentry, Peikert and Vaikuntanathan, as the
specification describes it (§2.2, p. 10, and §2.3.2, pp. 12–13).

Source: [P.-A. Fouque et al., *Falcon* (§3.10, Algorithm 16, p. 45)][fouque2020falcon]
(verification: $c = H(r \| m)$, $s_1 = c - s_2 h \bmod q$ with coefficients normalized to
$\lceil -q/2 \rceil$ to $\lfloor q/2 \rfloor$, and the test
$\lVert (s_1, s_2) \rVert^2 \le \lfloor \beta^2 \rfloor$) and §3.3, Eq. (3.10), p. 24 (the norm is
the coefficient-wise Euclidean norm); [C. Gentry, C. Peikert and V. Vaikuntanathan, *Trapdoors for
Hard Lattices and New Cryptographic Constructions*, STOC 2008][gentry2008trapdoors], for the
hash-and-sign framework (not read; unverified). -/
def Verify {α : Type*} (q n : ℕ) [NeZero n] (H : List α → NegacyclicRing (ZMod q) n) (β : ℝ)
    (h : NegacyclicRing (ZMod q) n) (m r : List α) (s₂ : Fin n → ℤ) : Prop :=
  ∑ i, centeredCoeffs (H (r ++ m) - ofIntCoeffs s₂ * h) i ^ 2 + ∑ i, s₂ i ^ 2 ≤ ⌊β ^ 2⌋

/-- **Verification against $\beta^2$.** In the setting of `Verify`, the signature $(r, s_2)$ on
$m$ is accepted exactly when $\sum_{i<n} s_{1,i}^2 + \sum_{i<n} s_{2,i}^2 \le \beta^2$, with the
real number $\beta^2$ in place of $\lfloor \beta^2 \rfloor$, since the squared norm is an
integer.

Source: derived here; [P.-A. Fouque et al., *Falcon* (§3.10, paragraph after Algorithm 16,
p. 45)][fouque2020falcon] compares the integer squared norm with $\lfloor \beta^2 \rfloor$. -/
theorem verify_iff_le_sq {α : Type*} (H : List α → NegacyclicRing (ZMod q) n) (β : ℝ)
    (h : NegacyclicRing (ZMod q) n) (m r : List α) (s₂ : Fin n → ℤ) :
    Verify q n H β h m r s₂ ↔
      ((∑ i, centeredCoeffs (H (r ++ m) - ofIntCoeffs s₂ * h) i ^ 2 + ∑ i, s₂ i ^ 2 : ℤ) : ℝ) ≤
        β ^ 2 :=
  Int.le_floor

/-- **Acceptance of short coset points.** In the setting of `Verify`, let
$s_1 = \sum_{i<n} s_{1,i} X^i$ and $s_2 = \sum_{i<n} s_{2,i} X^i$ be integer polynomials with
$s_1 + s_2 h = H(r \| m)$ in $R_q$ (both reduced modulo $q$) and
$\sum_{i<n} s_{1,i}^2 + \sum_{i<n} s_{2,i}^2 \le \lfloor \beta^2 \rfloor$. Then verification
accepts the signature $(r, s_2)$ on $m$. The coefficients of $s_1$ need not be centered: the
verifier's centered representatives have squares no larger. The statement is about the decoded
pair: it is not an end-to-end correctness statement for the source's signing, encoding and
decoding.

Source: derived here; in [P.-A. Fouque et al., *Falcon* (§3.9.1, Algorithm 10, p. 39; §3.10,
Algorithm 16, p. 45)][fouque2020falcon] the signer computes such a short pair $(s_1, s_2)$
internally, with $s_1 + s_2 h = c \bmod q$ and
$\lVert (s_1, s_2) \rVert^2 \le \lfloor \beta^2 \rfloor$, and returns the salt and the encoded
$s_2$. -/
theorem verify_of_add_mul_eq {α : Type*} (H : List α → NegacyclicRing (ZMod q) n) (β : ℝ)
    (h : NegacyclicRing (ZMod q) n) (m r : List α) (s₁ s₂ : Fin n → ℤ)
    (hcoset : ofIntCoeffs s₁ + ofIntCoeffs s₂ * h = H (r ++ m))
    (hnorm : ∑ i, s₁ i ^ 2 + ∑ i, s₂ i ^ 2 ≤ ⌊β ^ 2⌋) :
    Verify q n H β h m r s₂ := by
  have hs₁ : H (r ++ m) - ofIntCoeffs s₂ * h = ofIntCoeffs s₁ := by
    rw [← hcoset, add_sub_cancel_right]
  refine le_trans ?_ hnorm
  rw [hs₁]
  apply add_le_add_left
  refine Finset.sum_le_sum fun i _ => ?_
  simp only [centeredCoeffs, ofIntCoeffs, LinearEquiv.apply_symm_apply]
  -- The centered representative has the least square among the integers with its residue.
  rcases eq_or_ne q 0 with rfl | hq
  · rfl
  · have : NeZero q := ⟨hq⟩
    exact Int.natAbs_le_iff_sq_le.mp (ZMod.natAbs_min_of_le_div_two q _ (s₁ i)
      (ZMod.coe_valMinAbs _) (ZMod.natAbs_valMinAbs_le _))

end Cslib.Crypto.Signatures.Falcon
