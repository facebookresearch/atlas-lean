/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import CSLibExt.Crypto.Framework.Asymptotic
public import CSLibExt.Crypto.PublicKey.ElGamal.GroupFamily
public import CSLibExt.Crypto.PublicKey.ElGamalCPA

/-!
# Semantic security of multiplicative ElGamal and DDH over a group family

`ElGamal.GroupFamily.semanticallySecure_iff_ddh` states that ElGamal (`ElGamal.scheme`) over a
decodable prime-order cyclic group family (`Families.cyclicGroupFamily`) with a deterministic setup
is semantically secure if and only if DDH holds for that setup. Efficient adversaries and
distinguishers are uniform polynomial-time bitstring functions (`IsPolyTime`) with polynomially
many uniform random bits, wrapped by `ElGamal.GroupFamily.cpaAdversary` and
`ElGamal.GroupFamily.ddhDistinguisher`. The advantages are the bit-guessing advantage
`pubCpaAdvantage` and `ElGamal.ddhAdvantage`, and negligibility is `Framework.NegligibleAdv`.
Semantic security is thus indistinguishability under chosen-plaintext attack, measured by the
bit-guessing CPA advantage, and not the simulation-based notion
`SemanticSecurity.SemanticallySecure` of `CSLibExt.Crypto.PublicKey.SemanticSecurity`.

The exact converse reduction in a fixed group, an adversary with half the DDH advantage of a given
distinguisher, is `ElGamal.pubCpaAdvantage_cpaOfDdh` in `CSLibExt.Crypto.PublicKey.ElGamalCPA`.
-/

namespace Cslib.Crypto.PublicKey.ElGamal.GroupFamily

open MetaMathlibExt (BitstringEncoding)
open Cslib.Complexity (IsPolyTime)
open Cslib.Crypto.Framework (NegligibleAdv pubCpaAdvantage)
open Cslib.Crypto.PublicKey.Families (GroupFamilyAlgorithms cyclicGroupFamily setup)

/-- **Multiplicative ElGamal is semantically secure if and only if DDH holds.**

Let $D$ be a type of group descriptions with a bitstring encoding. For each $d \in D$ let $G_d$ be
a finite commutative group, $q_d \ge 1$ a natural number and $g_d \in G_d$, and fix a bitstring
encoding of the pairs $(d, x)$ with $x \in G_d$. Let $F$ be candidate algorithms of a group family
for these data, with element encodings $\mathrm{enc}_d : G_d \to \{0, 1\}^*$, that form both a
prime-order cyclic group family and a decodable cyclic group family. That is: the sampler of $F$,
its algorithms that give the encoded generator and the order of a description, its
multiplication, inversion and equality algorithms on encoded elements, and its element encoding
(for the fixed encoding of pairs) are polynomial-time; one polynomial in $n$ bounds the length of
the encoding of every pair $(d, x)$ plus that of $\mathrm{enc}_d(x)$ for every description $d$
that the setup of $F$ can produce at $n$; and at every such $d$, the algorithms give
$\mathrm{enc}_d(g_d)$ and $q_d$, $G_d$ has exactly $q_d$ elements, all of them powers of $g_d$,
$q_d$ is prime, $\mathrm{enc}_d$ is injective, the three algorithms compute the encodings of
products and inverses and decide equality of encoded elements, and one polynomial-time test
decides for every bitstring $s$ whether $s = \mathrm{enc}_d(x)$ for some $x \in G_d$. Let
$\delta : \mathbb{N} \to D$ be a deterministic schedule for $F$: for every $n \in \mathbb{N}$, the
setup of $F$ at $n$, which runs the sampler of $F$ on the bitstring $1^n$ of $n$ ones and on
uniformly random bits, outputs $\delta(n)$ with probability one.

For $n \in \mathbb{N}$ write $d_n = \delta(n)$ and $g = g_{d_n}$, and let $E_n$ be multiplicative
ElGamal over $G_{d_n}$ with exponents in $\mathbb{Z}/q_{d_n}\mathbb{Z}$: key generation draws a
uniform exponent $\alpha$ and publishes $u = g^{\alpha}$, and a message $m \in G_{d_n}$ is
encrypted as $(g^{\beta}, u^{\beta} m)$ for a uniform exponent $\beta$. A power with an exponent
$a \in \mathbb{Z}/q_{d_n}\mathbb{Z}$ uses the representative of $a$ in
$\{0, \dots, q_{d_n} - 1\}$.

An efficient algorithm is given by a polynomial $p$ with natural-number coefficients and by
functions that are computable in polynomial time for the canonical bitstring encodings of their
inputs and outputs, where descriptions use the given encoding of $D$. At $n$, each of these
functions receives $1^n$, $d_n$, the encodings $\mathrm{enc}_{d_n}$ of its group inputs and one
uniformly random string of $p(n)$ bits, the same string for all of them.
* An efficient CPA adversary consists of such a $p$, a chooser and a guesser. In the CPA game
  at $n$, a public key $u$ is drawn by the key generation of $E_n$ and a challenge bit $b$
  uniformly. The chooser maps $1^n$, $d_n$, the encoding of $u$ and the random string to two
  bitstrings, the challenge messages, each read as the element of $G_{d_n}$ that it encodes, or
  as $1$ if it encodes none. Given an encryption $(w_1, w_2)$ under $u$ of the challenge message
  selected by $b$, the guesser maps $1^n$, $d_n$, the encodings of $u$, $w_1$ and $w_2$ and the
  random string to a guess $\hat b$. The advantage of the adversary at $n$ is
  $|\Pr[\hat b = b] - 1/2|$.
* An efficient DDH distinguisher consists of such a $p$ and one function, which maps $1^n$, $d_n$,
  the encodings of three elements of $G_{d_n}$ and the random string to a bit. Its advantage at
  $n$ is $|P_{\mathrm{real}} - P_{\mathrm{rand}}|$, where $P_{\mathrm{real}}$ and
  $P_{\mathrm{rand}}$ are the probabilities that it outputs true on $(g^x, g^y, g^{xy})$ and on
  $(g^x, g^y, g^z)$, for $x, y, z \in \mathbb{Z}/q_{d_n}\mathbb{Z}$ and the random string drawn
  uniformly and independently.

A function $\varepsilon : \mathbb{N} \to \mathbb{R}$ is negligible if there is a function
$e : \mathbb{N} \to \mathbb{Q}$ with $\varepsilon(n) \le e(n)$ for all $n$ such that for every
$c \in \mathbb{N}$ there is $N$ with $e(n) \le 1/n^c$ for all $n \ge N$.

Then $(E_n)$ is semantically secure, that is, every efficient CPA adversary has negligible
advantage, if and only if DDH holds for $\delta$, that is, every efficient DDH distinguisher has
negligible advantage.

Sources:
- [D. Boneh and V. Shoup, *A Graduate Course in Applied Cryptography* (Exercise 11.5(a) and (b),
  p. 459; Attack Game 10.6 and Definition 10.8, pp. 410–411; §10.5.2, Definition 10.9,
  pp. 413–414; Attack Game 11.1, Definition 11.2 and (11.1), pp. 436–437; Definitions 2.8, 2.9
  and 2.11, pp. 30 and 33)][boneh2023graduate]. Exercise 11.5 states the equivalence for a cyclic
  group of prime order, with semantic security and DDH as in the attack games and definitions
  cited, read for group families as in §10.5.2; the CPA advantage here is their bit-guessing
  advantage of (11.1), half of their semantic-security advantage. This statement takes efficient
  algorithms to be polynomial-time functions with polynomially many uniform random bits, takes
  the schedule to be deterministic, and reads a challenge string that encodes no element as $1$.
  In Boneh and Shoup, an efficient algorithm may run past a polynomial time bound with negligible
  probability (Definitions 2.8 and 2.11), the system parameter is generated by an efficient
  probabilistic algorithm (Definition 2.9), and the adversary submits two messages of the message
  space (Attack Game 11.1).
- [T. ElGamal, *A Public Key Cryptosystem and a Signature Scheme Based on Discrete Logarithms*,
  IEEE Transactions on Information Theory 31(4), 1985][elgamal1985public] (not read;
  unverified). -/
public theorem_wanted semanticallySecure_iff_ddh {D : Type} [BitstringEncoding D]
    {G : D → Type} {inputEncoding : BitstringEncoding (Sigma G)}
    [∀ d, CommGroup (G d)] [∀ d, Fintype (G d)] {q : D → ℕ} [∀ d, NeZero (q d)]
    {g : (d : D) → G d} (F : GroupFamilyAlgorithms D G)
    (hprime : (cyclicGroupFamily D G inputEncoding q g).1.primeOrder F)
    (hdecodable : (cyclicGroupFamily D G inputEncoding q g).1.decodable F)
    (sched : ℕ → D) (hsched : ∀ n, setup F n = PMF.pure (sched n)) :
    (∀ (budget : Polynomial ℕ)
        (chooser : List Bool × D × List Bool × List Bool → List Bool × List Bool)
        (guesser : List Bool × D × List Bool × (List Bool × List Bool) × List Bool → Bool),
        IsPolyTime chooser → IsPolyTime guesser →
        NegligibleAdv fun n => pubCpaAdvantage (scheme (q (sched n)) (g (sched n)))
          (cpaAdversary F budget chooser guesser n (sched n))) ↔
      ∀ (budget : Polynomial ℕ)
        (dist : List Bool × D × (List Bool × List Bool × List Bool) × List Bool → Bool),
        IsPolyTime dist →
        NegligibleAdv fun n => ddhAdvantage (q (sched n)) (g (sched n))
          (ddhDistinguisher F budget dist n (sched n))

end Cslib.Crypto.PublicKey.ElGamal.GroupFamily
