# The three-variable entropy predicate forces uniform variables of one support size

Let $Y_1, Y_2, Y_3$ be jointly distributed discrete random variables with finite entropies that satisfy the [three-variable entropy predicate](three-variable-entropy-predicate.md) $\operatorname{TRIPLE}(Y_1, Y_2, Y_3)$. Then there is an integer $m \ge 1$ such that each $Y_i$ is uniformly distributed on a support of exactly $m$ values. In particular $H(Y_1) = H(Y_2) = H(Y_3) = \log_2 m$.

Equivalently, three discrete variables with finite entropies that are pairwise independent and of which each is almost surely a function of the other two are uniform on supports of one finite size.

## Depends on

- [The three-variable entropy predicate](three-variable-entropy-predicate.md)
- [Shannon entropy](../../entropy-and-mutual-information/shannon-entropy-and-kullback-leibler-divergence/shannon-entropy.md)

## Proof depends on

- [The three-variable entropy predicate as independence and functional dependence](the-triple-predicate-as-independence-and-functional-dependence.md)
- [Pairwise independent variables that determine one another are uniform of one support size](pairwise-independent-mutually-determined-variables-are-uniform.md)

## Expansion

The page on [affine entropic constraints](affine-entropic-constraints-are-undecidable.md) names this step after Zhang and Yeung. The translation of the entropy equalities into pairwise independence and functional dependence and the counting argument on the supports have pages, listed above. It remains to compare the statement with the article of Zhang and Yeung, cited below.

## Related topics

- [Equal uniform support sizes can be tested by two triples](uniform-support-size-equality.md), whose "if" direction uses this statement for each of the two triples.

## Sources

- C. T. Li, "The undecidability of conditional affine information inequalities and conditional independence implication with a binary constraint", IEEE Transactions on Information Theory 68 (2022), 7685–7701, doi:10.1109/TIT.2022.3190800; arXiv:2104.05634v4, Section IV-A, before equation (1), p. 5 (not read; unverified), which states this implication, attributes it to Zhang and Yeung, and uses the predicate to impose uniformity.
- Z. Zhang and R. W. Yeung, "A non-Shannon-type conditional inequality of information quantities", IEEE Transactions on Information Theory 43 (1997), no. 6, 1982–1986 (not read; unverified), for the implication.
- The proof given with this page is derived here.
