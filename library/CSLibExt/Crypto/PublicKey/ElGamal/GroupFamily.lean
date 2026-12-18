/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Crypto.Framework.Games
public import CSLibExt.Crypto.PublicKey.CyclicGroupFamilies

/-!
# Bitstring adversaries against ElGamal over a group family

Fix candidate algorithms `F : Families.GroupFamilyAlgorithms D G` of a group family, with element
encodings `F.encode d : G d → List Bool`. The two definitions here turn functions on bitstrings
into the group-level adversaries that the existing games take, so that efficiency can be stated as
polynomial-time computability (`IsPolyTime`) of those functions.

* `ddhDistinguisher F budget dist n d`: the distinguisher, in the form that `ElGamal.ddhAdvantage`
  takes, that runs `dist` on the unary security parameter `1ⁿ`, the description `d`, the
  encodings of its three group inputs and its `budget.eval n` random bits.
* `cpaAdversary F budget chooser guesser n d`: the framework adversary `PubCPAAdversary` against a
  scheme with public keys and messages in `G d` and ciphertexts in `G d × G d`, such as
  `ElGamal.scheme`. Its coins are `budget.eval n` uniform bits, which both stages see. The first
  stage runs `chooser` on `1ⁿ`, `d`, the encoded public key and the bits, and reads each of the two
  returned strings as the element it encodes, or as `1` when it encodes none
  (`Function.extend`); the second runs `guesser` on `1ⁿ`, `d`, the encoded public key, the encoded
  ciphertext and the bits.

The coins are uniform bits only, as in the polynomial-time adversaries of
`Framework.pubCCA1Secure` and `Framework.pubCCAVariantSecure`; neither definition assumes any
efficiency.

## References

* [D. Boneh and V. Shoup, *A Graduate Course in Applied Cryptography* (§10.5.2, pp. 413–414;
  Attack Game 11.1, p. 436; §11.2.1, p. 438)][boneh2023graduate]
-/

@[expose] public section

namespace Cslib.Crypto.PublicKey.ElGamal.GroupFamily

open Cslib.Crypto.Framework (PubCPAAdversary)
open Cslib.Crypto.PublicKey.Families (GroupFamilyAlgorithms)

variable {D : Type} {G : D → Type}

/-- **DDH distinguisher run on bitstrings.** Let $D$ be a type of group descriptions and, for each
$d \in D$, let $G_d$ be a type with an encoding $\mathrm{enc}_d : G_d \to \{0, 1\}^*$ of its
elements as bitstrings, the element encoding of candidate algorithms of a group family with these
descriptions and groups. Let $p$ be a polynomial with natural-number coefficients and let $f$ be a
function that maps a bitstring, a description, a triple of bitstrings and a further bitstring to a
bit. For $n \in \mathbb{N}$ and $d \in D$, the distinguisher maps three elements $x, y, z \in G_d$
and coins $r = (r_1, \dots, r_{p(n)}) \in \{0, 1\}^{p(n)}$ to the bit
$$f\bigl(1^n, d, (\mathrm{enc}_d(x), \mathrm{enc}_d(y), \mathrm{enc}_d(z)),
r_1 r_2 \cdots r_{p(n)}\bigr),$$
where $1^n$ is the bitstring of $n$ ones.

Source: derived here, after [D. Boneh and V. Shoup, *A Graduate Course in Applied Cryptography*
(§10.5.2, pp. 413–414)][boneh2023graduate]. -/
def ddhDistinguisher (F : GroupFamilyAlgorithms D G) (budget : Polynomial ℕ)
    (dist : List Bool × D × (List Bool × List Bool × List Bool) × List Bool → Bool) (n : ℕ)
    (d : D) (x y z : G d) (coins : Fin (budget.eval n) → Bool) : Bool :=
  dist (List.replicate n true, d, (F.encode d x, F.encode d y, F.encode d z), List.ofFn coins)

/-- **CPA adversary against ElGamal run on bitstrings.** Let $D$ be a type of group descriptions
and, for each $d \in D$, let $G_d$ be a type with an element $1$ and an encoding
$\mathrm{enc}_d : G_d \to \{0, 1\}^*$ of its elements as bitstrings, the element encoding of
candidate algorithms of a group family with these descriptions and groups. For a bitstring $s$ let
$\mathrm{dec}_d(s)$ be a fixed choice of an element $x \in G_d$ with $\mathrm{enc}_d(x) = s$ if
there is one, and $1$ otherwise. Let $p$ be a polynomial with natural-number coefficients, let $c$
be a function that maps a bitstring, a description and two further bitstrings to a pair of
bitstrings, and let $h$ be a function that maps a bitstring, a description, a bitstring, a pair of
bitstrings and a further bitstring to a bit.

For $n \in \mathbb{N}$ and $d \in D$ this is the following adversary in the public-key CPA game,
with public keys and messages in $G_d$ and ciphertexts in $G_d \times G_d$. Its coins
$r = (r_1, \dots, r_{p(n)}) \in \{0, 1\}^{p(n)}$ are drawn uniformly; write $\bar r$ for the
bitstring $r_1 r_2 \cdots r_{p(n)}$ and $1^n$ for the bitstring of $n$ ones. On the public key $u$
and coins $r$ it chooses the two messages $\mathrm{dec}_d(s_0)$ and $\mathrm{dec}_d(s_1)$, where
$(s_0, s_1) = c(1^n, d, \mathrm{enc}_d(u), \bar r)$. On the public key $u$, a ciphertext
$(w_1, w_2)$ and coins $r$ it guesses the bit
$h(1^n, d, \mathrm{enc}_d(u), (\mathrm{enc}_d(w_1), \mathrm{enc}_d(w_2)), \bar r)$.

Source: derived here, after [D. Boneh and V. Shoup, *A Graduate Course in Applied Cryptography*
(Attack Game 11.1, p. 436; §11.2.1, p. 438)][boneh2023graduate]. -/
noncomputable def cpaAdversary [∀ d, One (G d)] (F : GroupFamilyAlgorithms D G)
    (budget : Polynomial ℕ)
    (chooser : List Bool × D × List Bool × List Bool → List Bool × List Bool)
    (guesser : List Bool × D × List Bool × (List Bool × List Bool) × List Bool → Bool)
    (n : ℕ) (d : D) :
    PubCPAAdversary (G d) (G d) (G d × G d) (Fin (budget.eval n) → Bool) where
  coins := Cslib.Probability.PMF.uniformOfFintype _
  choose u r :=
    let s := chooser (List.replicate n true, d, F.encode d u, List.ofFn r)
    (Function.extend (F.encode d) id 1 s.1, Function.extend (F.encode d) id 1 s.2)
  guess u w r :=
    guesser (List.replicate n true, d, F.encode d u, (F.encode d w.1, F.encode d w.2),
      List.ofFn r)

end Cslib.Crypto.PublicKey.ElGamal.GroupFamily

end
