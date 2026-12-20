# The precision of a Teichmüller partial sum

Let $p$ be prime, and let $R$ be a perfect commutative ring with identity of characteristic $p$: the map $F:a\mapsto a^p$ is bijective on $R$. For a $p$-typical Witt vector $x=(x_0,x_1,\ldots)$ over $R$ and any integer $n\geq0$, one has the following divisibility in $W_p(R)$:

$$
 p^{n+1}\ \bigm|\ x-\sum_{i=0}^{n} [F^{-i}(x_i)]\,p^i .
$$

Here $[\,\cdot\,]$ is the Teichmüller lift and $F^{-i}$ means $i$ iterations of the inverse of Frobenius, with $F^0$ the identity. The term at index $n$ is included in the sum.

## Sources

- Joseph Rabinoff, [*The Theory of Witt Vectors*](https://arxiv.org/pdf/1409.7445v1), arXiv:1409.7445v1 (26 September 2014), Theorem 2.13 and its proof, p. 8, and Theorem 5.14 with proof, pp. 20–21, for expansion with inverse Frobenius on the Witt coordinates. The displayed assertion records finite precision rather than an infinite series identity.
- Mathlib, revision `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`: [WittVector.dvd_sub_sum_teichmuller_iterateFrobeniusEquiv_coeff](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/RingTheory/WittVector/TeichmullerSeries.lean#L92 "WittVector.dvd_sub_sum_teichmuller_iterateFrobeniusEquiv_coeff").
