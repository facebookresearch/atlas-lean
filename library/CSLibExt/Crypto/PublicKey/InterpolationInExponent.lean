/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Crypto.PublicKey.DiffieHellman
public import Mathlib.Algebra.Field.ZMod
public import Mathlib.LinearAlgebra.Lagrange

/-!
# Lagrange interpolation in the exponent

For a finite set $J$ of nodes in a field and a point $x$, the Lagrange interpolation coefficient
$\lambda_j = \prod_{j' \in J \setminus \{j\}} (x - j') / (j - j')$ is the value at $x$ of
Mathlib's Lagrange basis polynomial `Lagrange.basis J id j`.

* `eval_eq_sum_eval_basis_mul`: over a field, a polynomial of degree less than the number of
  nodes in `J` takes at `x` the value $\sum_{j \in J} \lambda_j\, \omega(j)$.
* `gpow_eval_eq_prod_gpow`: for a prime `q` and an element `g` of a group with `g ^ q = 1`,
  $g^{\omega(j^*)} = \prod_{j \in J} (g^{\omega(j)})^{\lambda_j}$, with exponents in `ZMod q`
  (`Cslib.Crypto.PublicKey.gpow`).

## References

* [D. Boneh and V. Shoup, *A Graduate Course in Applied Cryptography* (§22.1.1, Lemma 22.1,
  p. 928, and Corollary 22.2, p. 929)][boneh2023graduate]
* [A. Shamir, *How to Share a Secret* (pp. 612–613)][shamir1979share] (not read; unverified)
-/

@[expose] public section

namespace Cslib.Crypto.PublicKey

open Polynomial

/-- **Linearity of interpolation.** Let $F$ be a field, $J \subseteq F$ a finite set of $t$
nodes and $x \in F$. For every polynomial $\omega$ over $F$ of degree less than $t$,
$\omega(x) = \sum_{j \in J} \lambda_j\, \omega(j)$, where $\lambda_j$ is the value at $x$ of
Mathlib's Lagrange basis polynomial `Lagrange.basis J id j`, that is
$\lambda_j = \prod_{j' \in J \setminus \{j\}} \frac{x - j'}{j - j'}$.
The set $J$ may be empty and $x$ may lie in $J$.

Source: [D. Boneh and V. Shoup, *A Graduate Course in Applied Cryptography* (§22.1.1,
Lemma 22.1 and its proof, p. 928)][boneh2023graduate], for $F = \mathbb{Z}_q$ with $q$ prime;
the statement for every field is derived here. The interpolation of a polynomial of degree less
than $t$ from its values at $t$ points of $\mathbb{Z}_q$ is also in
[A. Shamir, *How to Share a Secret* (pp. 612–613)][shamir1979share] (not read; unverified). -/
theorem eval_eq_sum_eval_basis_mul {F : Type*} [Field F] [DecidableEq F] (J : Finset F)
    (x : F) {ω : F[X]} (hω : ω.degree < J.card) :
    ω.eval x = ∑ j ∈ J, (Lagrange.basis J id j).eval x * ω.eval j := by
  conv_lhs => rw [Lagrange.eq_interpolate (s := J) (v := id) (Set.injOn_id _) hω]
  rw [Lagrange.interpolate_apply, eval_finsetSum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [eval_mul, eval_C, mul_comm]
  rfl

/-- **Lagrange interpolation in the exponent.** Let $q$ be prime, let `js` list $t$ distinct
nodes $j \in \mathbb{Z}_q$, with $J$ the set of them, and let $j^* \in \mathbb{Z}_q$. Let $G$ be
a group and $g \in G$ with $g^q = 1$, and for $h \in G$ and $a \in \mathbb{Z}_q$ write $h^a$ for
`gpow h a`, that is $h^n$ for the representative $n \in \{0, \dots, q - 1\}$ of $a$. For every
polynomial $\omega$ over $\mathbb{Z}_q$ of degree less than $t$,
$g^{\omega(j^*)} = \prod_{j} (g^{\omega(j)})^{\lambda_j}$, the product taken over `js` in its
order, where $\lambda_j$ is the value at $j^*$ of Mathlib's Lagrange basis polynomial
`Lagrange.basis J id j`, that is
$\lambda_j = \prod_{j' \in J \setminus \{j\}} \frac{j^* - j'}{j - j'}$. The list may be empty
and $j^*$ may be one of the nodes.

Source: [D. Boneh and V. Shoup, *A Graduate Course in Applied Cryptography* (§22.1.1,
Corollary 22.2 and its proof, p. 929)][boneh2023graduate], for a group of prime order $q$ and
any $h \in G$ in place of $g$; the statement for every element with $g^q = 1$ is derived
here. -/
theorem gpow_eval_eq_prod_gpow {G : Type*} [Group G] {q : ℕ} [Fact q.Prime] {g : G}
    (hg : g ^ q = 1) {js : List (ZMod q)} (hjs : js.Nodup) (jstar : ZMod q)
    {ω : (ZMod q)[X]} (hω : ω.degree < js.length) :
    gpow g (ω.eval jstar) =
      (js.map fun j =>
        gpow (gpow g (ω.eval j)) ((Lagrange.basis js.toFinset id j).eval jstar)).prod := by
  have : NeZero q := ⟨(Fact.out : q.Prime).ne_zero⟩
  have hcard : js.toFinset.card = js.length := List.toFinset_card_of_nodup hjs
  rw [eval_eq_sum_eval_basis_mul js.toFinset jstar (hcard ▸ hω), List.sum_toFinset _ hjs]
  generalize js.toFinset = J
  clear hω hcard hjs
  induction js with
  | nil => simp
  | cons a l ih =>
    rw [List.map_cons, List.sum_cons, gpow_add hg, List.map_cons, List.prod_cons, ih,
      mul_comm ((Lagrange.basis J id a).eval jstar), gpow_mul hg]

end Cslib.Crypto.PublicKey
