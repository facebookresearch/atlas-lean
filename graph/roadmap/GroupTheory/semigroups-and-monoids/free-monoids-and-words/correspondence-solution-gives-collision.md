# A correspondence solution gives two different generator factorizations

Let $((u_i,v_i))_{i=0}^{k-1}$ enumerate a symmetric Post correspondence instance over $\{0,1\}$ without repetitions, and let $\Gamma$ be its marked-word generator set with index codes $c_i$. If $j_1,\ldots,j_n$ are indices of a solution, with $n\ge 1$ and $0\le j_t<k$ for $1\le t\le n$, then

$$
\left(\prod_{t=1}^{n-1}(u_{j_t},2c_{j_t})\right)(u_{j_n},2c_{j_n}3)
=
(\varepsilon,2)\left(\prod_{t=1}^{n-1}(v_{j_t},c_{j_t}2)\right)(v_{j_n},c_{j_n}3).
$$

The products are taken in increasing index order, with the parenthesized factors omitted when $n=1$. The right-hand factorization begins with $(\varepsilon,2)$ and the left-hand one does not, so $\Gamma$ does not freely generate its subsemigroup.

## Depends on

- [Symmetric Post correspondence problem](symmetric-post-correspondence.md)
- [Marked-word generators for a symmetric correspondence instance](marked-word-generators-for-symmetric-pcp.md)
- [Is Free](../../../TheoryOfComputation/undecidable-problems/matrix-and-dynamical-systems/matrix-mortality-and-freeness/is-free.md)

## Proof depends on

None.

## Sources

- J.-C. Birget and A. L. Talambutsa, "The symmetric Post correspondence problem, and errata for the freeness problem for matrix semigroups", International Journal of Algebra and Computation 32 (2022), 1261–1274, doi:10.1142/S0218196722500540; arXiv:2112.02408v2, Section 3.2, Lemma 3.2, first displayed relation in the forward implication, p. 7.
