# Equal uniform support sizes can be tested by two triples

Let $Y,Z$ be jointly distributed countable-valued random variables with finite entropies. For a discrete variable $A$ with probabilities $p(a)$, its support is the set of $a$ with $p(a)>0$, and its entropy in bits is $-\sum_{a:p(a)>0}p(a)\log_2 p(a)$. Write $T(A,B,C)$ when the three variables are pairwise independent and each is almost surely a function of the other two. Then $Y$ and $Z$ are both uniform on finite supports of the same size if and only if their joint law admits a jointly distributed extension by countable-valued, finite-entropy variables $U,V,W$ satisfying $T(Y,U,V)$ and $T(Z,U,W)$. Denote this existential condition by $E(Y,Z)$. No independence between $Y$ and $Z$ is assumed.

## Depends on

- [Shannon entropy](../../entropy-and-mutual-information/shannon-entropy-and-kullback-leibler-divergence/shannon-entropy.md)

## Proof depends on

None.

## Sources

- C. T. Li, "The undecidability of conditional affine information inequalities and conditional independence implication with a binary constraint", IEEE Transactions on Information Theory 68 (2022), 7685–7701, doi:10.1109/TIT.2022.3190800; arXiv:2104.05634v4, Section IV-A, equation (1), p. 5, and Section V-A, proof of Theorem 2, p. 13.
