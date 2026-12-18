/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import CSLibExt.Crypto.PublicKey.InterpolationInExponent
public import MathlibExt.Computability.BinaryNatEncoding
public import MathlibExt.Computability.Complexity

/-!
# Lagrange interpolation in the exponent, with polynomial-time coefficients

`exists_polyTime_lagrangeCoeff` states the interpolation identity, its form in the exponent,
and that the Lagrange coefficients are computable in polynomial time. The two identities alone
are `eval_eq_sum_eval_basis_mul` and `gpow_eval_eq_prod_gpow`.
-/

namespace Cslib.Crypto.PublicKey

open Polynomial

/-- **Lagrange interpolation in the exponent.** One polynomial-time function `coeffs` does the
following for every prime $q$, every list `js` of $t$ distinct nodes $j \in \mathbb{Z}_q$, with
$J$ the set of them, and every $j^* \in \mathbb{Z}_q$. Given $q$, the canonical representatives
in $\{0, \dots, q - 1\}$ of the nodes in the order of `js`, and that of $j^*$, it returns the
representatives of the Lagrange coefficients
$\lambda_j = \prod_{j' \in J \setminus \{j\}} \frac{j^* - j'}{j - j'}$, the value at $j^*$ of
Mathlib's Lagrange basis polynomial `Lagrange.basis J id j`, in the same order. For every
polynomial $\omega$ over $\mathbb{Z}_q$ of degree less than $t$,
$\omega(j^*) = \sum_{j \in J} \lambda_j\, \omega(j)$. For every group $G$ (in `Type`) and
$g \in G$ with $g^q = 1$, $g^{\omega(j^*)} = \prod_{j} (g^{\omega(j)})^{\lambda_j}$, the product
taken over `js` in its order, where $h^a$ for $h \in G$ and $a \in \mathbb{Z}_q$ is `gpow h a`,
$h^n$ for the representative $n$ of $a$. The list may be empty and $j^*$ may be one of the
nodes.

Inputs are `(q, nodes, j*)` and outputs the list of coefficients, with natural numbers in the
binary encoding and lists and pairs in the canonical bitstring encodings
(`MetaMathlibExt.BitstringEncoding`). Polynomial time is measured in the total encoded input
length: `IsPolyTime coeffs` asks for a machine that, on every encoded input tuple, halts within
the polynomial bound with the encoding of the value of `coeffs` on its output stack. Only the
correctness of that value is restricted, to inputs that encode a prime, distinct reduced nodes
and a reduced $j^*$.

Source: [D. Boneh and V. Shoup, *A Graduate Course in Applied Cryptography* (§22.1.1,
Lemma 22.1 and its proof, p. 928; Corollary 22.2 and its proof, p. 929)][boneh2023graduate],
for the two identities, in a group of prime order $q$ and with any $h \in G$ in place of $g$, and
for the claim that the $\lambda_j$ are efficiently computable given $J$ and $j^*$. The source
does not prove a running-time bound or fix an encoding; the encoding, and the hypothesis
$g^q = 1$ in place of a group of prime order, are this statement's choices. The interpolation of
a polynomial of degree less than $t$ from its values at $t$ points of $\mathbb{Z}_q$ is also in
[A. Shamir, *How to Share a Secret* (pp. 612–613)][shamir1979share] (not read; unverified). -/
public theorem_wanted exists_polyTime_lagrangeCoeff :
    ∃ coeffs : ℕ × List ℕ × ℕ → List ℕ,
      MetaMathlibExt.ComplexityTheory.IsPolyTime coeffs ∧
      ∀ (q : ℕ) [Fact q.Prime] (js : List (ZMod q)), js.Nodup → ∀ jstar : ZMod q,
        coeffs (q, js.map ZMod.val, jstar.val) =
            js.map (fun j => ((Lagrange.basis js.toFinset id j).eval jstar).val) ∧
          ∀ ω : (ZMod q)[X], ω.degree < js.length →
            ω.eval jstar =
                ∑ j ∈ js.toFinset, (Lagrange.basis js.toFinset id j).eval jstar * ω.eval j ∧
              ∀ (G : Type) [Group G] (g : G), g ^ q = 1 →
                gpow g (ω.eval jstar) =
                  (js.map fun j =>
                    gpow (gpow g (ω.eval j)) ((Lagrange.basis js.toFinset id j).eval jstar)).prod

end Cslib.Crypto.PublicKey
