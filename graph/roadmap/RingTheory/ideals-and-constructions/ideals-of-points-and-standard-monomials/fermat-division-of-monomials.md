# Division by Fermat binomials gives the projective reduction of a monomial

**Lemma (Beelen–Datta–Ghorpade, Proposition 2.3).** Let $q$ be a prime power, $m\ge 1$, and $k$ an algebraic extension of $\mathbb F_q$. In $k[x_0,\ldots,x_m]$, use a term order with $x_0\succ\cdots\succ x_m$. Divide by the ordered list of Fermat binomials $\Phi_{ij}=x_i^q x_j-x_i x_j^q$ for $0\le i<j\le m$, ordered first by $i$ and then by $j$.

The remainder of a monomial $\mu$ is its projective reduction $\bar\mu$. For $\mu=1$, set $\bar\mu=1$. Otherwise write $\mu=x_0^{a_0}\cdots x_m^{a_m}$ and let $\ell$ be the greatest index with $a_\ell>0$. Then $\bar\mu$ is the monomial of the same total degree whose exponents are zero at exactly the same indices, are congruent to the corresponding $a_i$ modulo $q-1$, and are less than $q$ at every index $i<\ell$.

## Depends on

- [Monomial order](../gr-bner-bases/monomial-order.md), for the prescribed variable order.
- [Division algorithm for multivariate polynomials](../gr-bner-bases/division-algorithm.md), for the remainder with respect to an ordered list of divisors.

## Proof depends on

- The replacement in equation (6), p. 5, decreases the weight used for termination. The conditions in equation (7), p. 6, preserve the zero exponents and the residue classes that determine the reduced monomial together with its total degree.

## Sources

- Peter Beelen, Mrinmoy Datta and Sudhir R. Ghorpade, [*Vanishing ideals of projective spaces over finite fields and a projective footprint bound*](https://doi.org/10.1007/s10114-018-8024-7), *Acta Mathematica Sinica, English Series* **35** (2019), no. 1, 47–63. [arXiv:1801.09139v2](https://arxiv.org/pdf/1801.09139v2), §2.2, Proposition 2.3 and equations (6)–(7), pp. 5–6.
