# A divisor at least the square root of a uniform support size can be tested

Let $Y,G$ be jointly distributed countable-valued random variables with finite entropies. For any variable $A$, write $\operatorname{supp}A$ for its set of values of positive probability. Write $T(A,B,C)$ when $A,B,C$ are pairwise independent and each is almost surely a function of the other two. Write $E(A,B)$ when the joint law of $(A,B)$ has an extension by countable-valued, finite-entropy variables $P,Q,R$ satisfying $T(A,P,Q)$ and $T(B,P,R)$. Then $Y$ and $G$ are both uniform on finite supports with $|\operatorname{supp}Y|$ dividing $|\operatorname{supp}G|$ and $|\operatorname{supp}G|\le|\operatorname{supp}Y|^2$ if and only if their joint law admits an extension by countable-valued, finite-entropy variables $Z,W,U,V$ such that $E(Y,Z)$, $E(G,U)$ and $E(Z,V)$ hold, $W$ is uniform on a finite support and independent of $Z$, $U$ and $(Z,W)$ are almost surely functions of one another, and $U$ is almost surely a function of $(Z,V)$. Denote this existential condition by $S(Y,G)$. No independence between $Y$ and $G$ is assumed.

## Depends on

- [Shannon entropy](../../entropy-and-mutual-information/shannon-entropy-and-kullback-leibler-divergence/shannon-entropy.md)

## Proof depends on

- [Equal uniform support sizes can be tested by two triples](uniform-support-size-equality.md)

## Sources

- C. T. Li, "The undecidability of conditional affine information inequalities and conditional independence implication with a binary constraint", IEEE Transactions on Information Theory 68 (2022), no. 12, 7685–7701, https://doi.org/10.1109/TIT.2022.3190800 (not read; unverified); arXiv:2104.05634v4, https://arxiv.org/abs/2104.05634v4: Section V-A, predicate GESQRT in the proof of Theorem 2, p. 14.
