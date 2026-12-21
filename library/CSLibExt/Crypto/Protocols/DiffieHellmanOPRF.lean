/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Crypto.Protocols.TwoMessage
public import CSLibExt.Crypto.PublicKey.DiffieHellman

/-!
# The Diffie–Hellman PRF and its blinded evaluation

Let `G` be a group, `q` a natural number, and `H : X → G` and `H' : X × G → Y` functions (the
hash functions). Exponents are residues: for `h : G` and `a : ZMod q`, `h ^ a` is
`Cslib.Crypto.PublicKey.gpow h a = h ^ a.val`.

* `dhPRF H H'`: the **Diffie–Hellman PRF** `F'(k, x) = H'(x, H(x) ^ k)`, with key `k : ZMod q`.
* `blindedExponentiation q H H'`: the **blinded-exponentiation protocol**, a
  `TwoMessageProtocol`. The receiver draws a uniform unit `ρ` of `ZMod q` and sends
  `v = H(x) ^ ρ`, the sender returns `w = v ^ k`, and the receiver outputs `H'(x, w ^ ρ⁻¹)`.

These are the function and the OPRF-mode protocol of RFC 9497 (Sections 3.3.1 and 2.1), written
multiplicatively. RFC 9497 works in a group of prime order `q`, takes nonzero keys and blinds,
and rejects an input whose hash is the identity. Here `G` is any group, the key ranges over all
of `ZMod q`, the blind over the units (the nonzero residues when `q` is prime), and every input
is accepted; `blindedExponentiation` needs `q ≠ 0`, so that `ρ` can be sampled. No result about
these definitions is stated here.

## References

* A. Davidson, A. Faz-Hernandez, N. Sullivan and C. A. Wood, "Oblivious Pseudorandom Functions
  (OPRFs) Using Prime-Order Groups", RFC 9497, Internet Research Task Force, December 2023,
  Sections 2.1, 3, 3.2, 3.3, 3.3.1 and 4.7.
* S. Jarecki, A. Kiayias, H. Krawczyk and J. Xu, "Highly-Efficient and Composable
  Password-Protected Secret Sharing (Or: How to Protect Your Bitcoin Wallet Online)", IEEE
  European Symposium on Security and Privacy (EuroS&P), 2016, pp. 276-291. Its abstract (IACR
  ePrint 2016/144) says that the paper gives a definition of an oblivious PRF (OPRF) in the UC
  framework; that definition is not stated here.
-/

@[expose] public section

namespace Cslib.Crypto.Protocols.OPRF

open Cslib.Crypto.PublicKey
open Cslib.Probability.PMF (uniformOfFintype)

variable {G X Y : Type*} [Group G] {q : ℕ}

/-- **Diffie–Hellman PRF.** Let $G$ be a group, $q$ a natural number, and $H : X \to G$ and
$H' : X \times G \to Y$ functions. The Diffie–Hellman PRF with key $k \in \mathbb{Z}/q\mathbb{Z}$
maps $x \in X$ to

$$F'(k, x) = H'(x, H(x)^k),$$

where, for $h \in G$ and $a \in \mathbb{Z}/q\mathbb{Z}$, $h^a$ is $h^n$ for the natural-number
value $n$ of $a$: its representative in $\{0, \dots, q - 1\}$ when $q > 0$, and $|a|$ when
$q = 0$ (in which case $\mathbb{Z}/q\mathbb{Z} = \mathbb{Z}$).

RFC 9497 computes this function in its *Evaluate* (Section 3.3.1), written additively, with $H$
its *HashToGroup* and $H'$ a hash of the length-prefixed input and group element. There the
group has prime order $q$ (Section 2.1), the key is nonzero (Section 3.2), and an input whose
hash is the identity is rejected (Section 3.3.1). Here $G$ is any group, $k$ ranges over all of
$\mathbb{Z}/q\mathbb{Z}$, $H$ and $H'$ are any functions, and every input is accepted.

Source: A. Davidson, A. Faz-Hernandez, N. Sullivan and C. A. Wood, "Oblivious Pseudorandom
Functions (OPRFs) Using Prime-Order Groups", RFC 9497, Internet Research Task Force, December
2023, Sections 2.1, 3.2 and 3.3.1. -/
def dhPRF (H : X → G) (H' : X × G → Y) (k : ZMod q) (x : X) : Y :=
  H' (x, gpow (H x) k)

variable (q) in
/-- **Blinded-exponentiation protocol.** Let $G$ be a group, $q \ne 0$ a natural number, and
$H : X \to G$ and $H' : X \times G \to Y$ functions. The blinded-exponentiation protocol is the
two-message protocol with keys $k \in \mathbb{Z}/q\mathbb{Z}$ in which

* the receiver, with input $x \in X$, draws $\rho$ uniformly from the group
  $(\mathbb{Z}/q\mathbb{Z})^*$ of units of $\mathbb{Z}/q\mathbb{Z}$ and sends $v = H(x)^\rho$;
* the sender, holding $k$, returns $w = v^k$;
* the receiver outputs $H'(x, w^{1/\rho})$, where $1/\rho$ is the inverse of $\rho$ in
  $(\mathbb{Z}/q\mathbb{Z})^*$.

Here, for $h \in G$ and $a \in \mathbb{Z}/q\mathbb{Z}$, $h^a$ is $h^n$ for the representative
$n \in \{0, \dots, q - 1\}$ of $a$.

This is the OPRF-mode protocol of RFC 9497 (*Blind*, *BlindEvaluate* and *Finalize*, Section
3.3.1, a two-message protocol by Sections 3 and 3.3), written multiplicatively, with $H$ its
*HashToGroup* and $H'$ its final hash. There the group has prime order $q$ (Section 2.1), the
blind is a random nonzero scalar (*RandomScalar* and *ScalarInverse*, Section 2.1; Section 4.7
on uniform sampling), the key is nonzero (Section 3.2), an input whose hash is the identity is
rejected (Section 3.3.1), and so is a received identity element (Section 3.3). Here $G$ is any
group, $k$ ranges over all of $\mathbb{Z}/q\mathbb{Z}$, $\rho$ over the units (the nonzero
residues when $q$ is prime), $H$ and $H'$ are any functions, and every input and message is
accepted.

Source: A. Davidson, A. Faz-Hernandez, N. Sullivan and C. A. Wood, "Oblivious Pseudorandom
Functions (OPRFs) Using Prime-Order Groups", RFC 9497, Internet Research Task Force, December
2023, Sections 2.1, 3, 3.2, 3.3, 3.3.1 and 4.7. -/
noncomputable def blindedExponentiation [NeZero q] (H : X → G) (H' : X × G → Y) :
    TwoMessageProtocol (ZMod q) X Y (ZMod q)ˣ G G where
  coins := uniformOfFintype (ZMod q)ˣ
  request x ρ := gpow (H x) (ρ : ZMod q)
  reply k v := gpow v k
  output x ρ w := H' (x, gpow w ((ρ⁻¹ : (ZMod q)ˣ) : ZMod q))

end Cslib.Crypto.Protocols.OPRF
