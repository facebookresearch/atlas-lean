# Inertia groups of a cyclotomic field over Q

Let $p$ be a prime number and $m = p^a m'$ with $a \ge 0$, $m' \ge 1$ and $p \nmid m'$. Let $K$ be a number field that is
an $m$-th cyclotomic extension of $\mathbb{Q}$, with ring of integers $\mathcal{O}_K$, let $\mathfrak{P}$ be a maximal ideal of
$\mathcal{O}_K$ containing $p$, and let

$$I(\mathfrak{P}) = \{\sigma \in \operatorname{Gal}(K/\mathbb{Q}) : \sigma(x) - x \in \mathfrak{P} \text{ for every } x \in \mathcal{O}_K\}$$

be its inertia group. Then the isomorphism
$\operatorname{Gal}(K/\mathbb{Q}) \cong (\mathbb{Z}/m\mathbb{Z})^\times$ of
[The Galois group of a cyclotomic field over Q](../galois-group-of-a-cyclotomic-field.md) maps $I(\mathfrak{P})$ onto the
kernel of the reduction map $(\mathbb{Z}/m\mathbb{Z})^\times \to (\mathbb{Z}/m'\mathbb{Z})^\times$, a group isomorphic to
$(\mathbb{Z}/p^a\mathbb{Z})^\times$. Equivalently, $I(\mathfrak{P})$ is the subgroup of the $\sigma \in \operatorname{Gal}(K/\mathbb{Q})$
that fix every $x \in K$ with $x^{m'} = 1$.

## Depends on

- [The Galois group of a cyclotomic field over Q](../galois-group-of-a-cyclotomic-field.md), for the isomorphism $\operatorname{Gal}(K/\mathbb{Q}) \cong (\mathbb{Z}/m\mathbb{Z})^\times$

## Expansion

This node is still to be broken down. A good expansion states and links:

- [The $p$-free part of $m$ gives a cyclotomic field unramified at $p$](is-unramified-in-div-max-pow.md), so that $I(\mathfrak{P})$
  fixes the $m'$-th roots of unity and its image lies in the kernel of the reduction map;
- the ramification index $e = \varphi(p^a)$ of $p$ in $K$ (Milne, *Algebraic Number Theory*, Theorem 6.4(c); in Mathlib,
  [`IsCyclotomicExtension.Rat.ramificationIdxIn_eq`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/NumberTheory/NumberField/Cyclotomic/Ideal.lean#L405 "IsCyclotomicExtension.Rat.ramificationIdxIn_eq")
  for $a \ge 1$);
- [Order of the inertia group](../../discriminants-ramification/card-inertia-eq-ramification-idx-in-mul.md), so that
  $I(\mathfrak{P})$ has order $e$, the residue field extension being separable;
- the order $\varphi(p^a)$ of the kernel of $(\mathbb{Z}/m\mathbb{Z})^\times \to (\mathbb{Z}/m'\mathbb{Z})^\times$, so that the inclusion of
  the first item is an equality.

## Sources

The sources a good expansion follows; none of them states the result as written above.

- J. S. Milne, *Algebraic Number Theory*, version 3.08 (2020), <https://www.jmilne.org/math/CourseNotes/ANT.pdf>:
  Theorem 6.4(c), p. 99 ("If $p$ ramifies in $\mathbb{Q}[\zeta]$ then $p \mid n$; more precisely, if $n = p^r \cdot m$ with $m$
  relatively prime to $p$, then $(p) = (\mathfrak{P}_1 \cdots \mathfrak{P}_s)^{\varphi(p^r)}$ in $\mathbb{Q}[\zeta]$ with the
  $\mathfrak{P}_i$ distinct primes in $\mathbb{Q}[\zeta]$"), and its proof, p. 99 ("$(p)$ ramifies totally in
  $\mathbb{Q}[\zeta_{p^r}]$, say $(p) = \mathfrak{p}^{\varphi(p^r)}$, but is unramified in $\mathbb{Q}[\zeta_m]$");
  Proposition 8.11(c), p. 140 ("The prime ideal $\mathfrak{P}_I$ is totally ramified in $L$, and
  $e(\mathfrak{P}/\mathfrak{P}_I) = e(\mathfrak{P}/\mathfrak{p})$"); Proposition 8.13, p. 141 ("(a) The decomposition group
  $H(\mathfrak{P})$ of $\mathfrak{P}$ over $L$ is $G(\mathfrak{P}) \cap H$. (b) Suppose further that $H$ is a normal subgroup
  of $G$, so that $G/H$ is the Galois group of $L/K$. The decomposition group of $\mathfrak{P}_L$ over $K$ is the image of
  $G(\mathfrak{P})$ in $G/H$").
