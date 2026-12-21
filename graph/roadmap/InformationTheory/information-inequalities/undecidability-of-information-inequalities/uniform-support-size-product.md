# Multiplication of uniform support sizes can be tested by independent copies

Let $\ell\ge 1$ be an integer, and let $Y_1,\ldots,Y_\ell,G$ be jointly distributed countable-valued random variables with finite entropies. The $Y_i$ need not be independent and may repeat. For any variable $A$, write $\operatorname{supp}A$ for its set of values of positive probability. Write $T(A,B,C)$ when $A,B,C$ are pairwise independent and each is almost surely a function of the other two. Write $E(A,B)$ when the joint law of $(A,B)$ has an extension by countable-valued, finite-entropy variables $P,Q,R$ satisfying $T(A,P,Q)$ and $T(B,P,R)$. Then $Y_1,\ldots,Y_\ell,G$ are all uniform on finite supports with $|\operatorname{supp}G|=\prod_{i=1}^{\ell}|\operatorname{supp}Y_i|$ if and only if their joint law admits an extension by countable-valued, finite-entropy variables $Z_1,\ldots,Z_\ell,U$ such that $E(Y_i,Z_i)$ holds for every $1\le i\le\ell$, $Z_i$ is independent of $(Z_1,\ldots,Z_{i-1})$ for every $2\le i\le\ell$, $E(G,U)$ holds, and $U$ and $(Z_1,\ldots,Z_\ell)$ are almost surely functions of one another.

## Depends on

- [Shannon entropy](../../entropy-and-mutual-information/shannon-entropy-and-kullback-leibler-divergence/shannon-entropy.md)

## Proof depends on

- [Equal uniform support sizes can be tested by two triples](uniform-support-size-equality.md)

## Sources

- C. T. Li, "The undecidability of conditional affine information inequalities and conditional independence implication with a binary constraint", IEEE Transactions on Information Theory 68 (2022), 7685–7701, doi:10.1109/TIT.2022.3190800; arXiv:2104.05634v4, Section V-A, product predicate in the proof of Theorem 2, p. 13.
