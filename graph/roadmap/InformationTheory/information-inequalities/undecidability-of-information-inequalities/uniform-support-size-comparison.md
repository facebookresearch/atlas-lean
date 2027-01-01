# Comparison of uniform support sizes can be tested

Let $Y,Z$ be jointly distributed countable-valued random variables with finite entropies. For any variable $A$, write $\operatorname{supp}A$ for its set of values of positive probability. For variables $A_1,\ldots,A_\ell,C$ with $\ell\ge1$, write $\Pi(A_1,\ldots,A_\ell;C)$ for the existential condition of the [product test](uniform-support-size-product.md) (an extension by variables $Z_1,\ldots,Z_\ell,U$ there), which by that page holds exactly when $A_1,\ldots,A_\ell,C$ are uniform on finite supports with $|\operatorname{supp}C|=\prod_{i=1}^{\ell}|\operatorname{supp}A_i|$. For variables $A,C$, write $S(A,C)$ for the existential condition of the [divisor and square-root test](uniform-support-size-divisor-and-square-root.md), which by that page holds exactly when $A$ and $C$ are uniform on finite supports with $|\operatorname{supp}A|$ dividing $|\operatorname{supp}C|$ and $|\operatorname{supp}C|\le|\operatorname{supp}A|^2$. Then $Y$ and $Z$ are both uniform on finite supports with $|\operatorname{supp}Y|\le|\operatorname{supp}Z|$ if and only if the joint law of $(Y,Z)$ admits an extension by a countable-valued, finite-entropy variable $U$ such that $\Pi(Y,Z;U)$ and $S(Z,U)$ hold. Denote this existential condition by $L(Y,Z)$. No independence between $Y$ and $Z$ is assumed.

## Depends on

- [Multiplication of uniform support sizes can be tested by independent copies](uniform-support-size-product.md)
- [A divisor at least the square root of a uniform support size can be tested](uniform-support-size-divisor-and-square-root.md)

## Proof depends on

- [Multiplication of uniform support sizes can be tested by independent copies](uniform-support-size-product.md)
- [A divisor at least the square root of a uniform support size can be tested](uniform-support-size-divisor-and-square-root.md)

## Sources

- C. T. Li, "The undecidability of conditional affine information inequalities and conditional independence implication with a binary constraint", IEEE Transactions on Information Theory 68 (2022), no. 12, 7685–7701, https://doi.org/10.1109/TIT.2022.3190800 (not read; unverified); arXiv:2104.05634v4, https://arxiv.org/abs/2104.05634v4: Section V-A, predicate LE in the proof of Theorem 2, p. 14.
