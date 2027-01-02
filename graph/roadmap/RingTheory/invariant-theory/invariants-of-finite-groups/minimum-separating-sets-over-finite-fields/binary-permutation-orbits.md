# Power-of-two elementary symmetric polynomials separate permutation orbits of binary vectors

Let $n\ge1$, let $V=\mathbb F_2^n$, and let $S_n$ act on this single copy of $V$ by permuting the coordinates. In $\mathbb F_2[V]^{S_n}$ write $s_t$ for the elementary symmetric polynomial of degree $t$, the sum of the squarefree monomials indexed by $t$-element subsets of $\{1,\ldots,n\}$, with an empty sum equal to zero.

For $0\le i\le n$, write $e_i$ for the vector with $i$ ones followed by $n-i$ zeros. If $\xi_r(i)$ denotes the bit in position $r$ in the binary expansion of $i$, starting with the units bit at $r=0$, then

$$
s_{2^r}(e_i)=\xi_r(i)\quad\text{in }\mathbb F_2\qquad(r\ge0).
$$

Consequently the family

$$
\{s_{2^r}:0\le r\le\lfloor\log_2 n\rfloor\}
$$

separates the $S_n$-orbits of $\mathbb F_2$-points of $V$ and has the least cardinality among all separating sets of polynomial invariants for this action. That cardinality is $\lfloor\log_2 n\rfloor+1=\lceil\log_2(n+1)\rceil$.

## Depends on

- [Symmetric group: the group of permutations of a set](../../../../GroupTheory/automorphisms/automorphism-groups/symmetric-group.md) and [Orbit of a point under a group action](../../../../GroupTheory/permutation-groups/group-actions/orbit.md), for the coordinate-permutation action on binary vectors and its representatives $e_i$.
- [The fixed subring of a group action](../fixed-subring.md) and [Multivariate polynomials over a commutative semiring](../../../../Algebra/polynomials/multivariate-polynomials-and-their-coefficients/polynomial-coefficient-tests/polynomials-with-an-arbitrary-variable-set.md), for the invariant subring of $\mathbb F_2[V]$.
- [Elementary symmetric polynomials](../../../../Algebra/polynomials/multivariate-polynomials-and-their-coefficients/symmetric-polynomials/elementary-polynomials.md) for $s_t$; the one-copy notation $s_t=\sigma_t(1)$ is that of Kemper–Lopatin–Reimers, §4 (v1, p. 8).
- [Minimum number of invariants separating finite-field orbits](minimum-cardinality.md) for the meaning of a separating set.
- The binary-digit convention preceding Remark 4.1 (v1, pp. 8–9) specifies the position $r$ in $\xi_r(i)$.

## Proof depends on

- [Number of fixed-cardinality subsets](../../../../SetTheory/finite-sets/card-powerset-card.md) counts the surviving squarefree monomials at $e_i$, so $s_{2^r}(e_i)$ is the reduction of $\binom{i}{2^r}$ modulo two.
- Remark 4.1 and Lemma 4.2(a) (v1, p. 9) use Legendre's formula for the exponent of two in a factorial to identify that parity with bit $r$ of $i$.
- A binary vector's number of ones determines its orbit, and the selected digits recover that number (proof of Lemma 4.3, v1, p. 9).
- [Minimum number of invariants separating finite-field orbits](minimum-cardinality.md) gives the lower bound $\lceil\log_2(n+1)\rceil$ for the $n+1$ orbits, the number of powers of two up to $n$ used in Lemma 4.3.

## Expansion

Formalize the bit evaluation of Lemma 4.2(a) and the cardinality-optimal separating family in Lemma 4.3 for the one-copy binary action.

## Sources

- Gregor Kemper, Artem Lopatin and Fabian Reimers, [*Separating invariants over finite fields*](https://doi.org/10.1016/j.jpaa.2021.106904), *Journal of Pure and Applied Algebra* **226** (2022), no. 4, article 106904. Locators for [arXiv:2011.07408v1](https://arxiv.org/abs/2011.07408v1): separation on rational points, pp. 1–2; lower bound in Theorem 1.1(1), p. 3; §4 and the one-copy notation, p. 8; Remark 4.1, Lemma 4.2(a) and Lemma 4.3 with their proofs, p. 9.
