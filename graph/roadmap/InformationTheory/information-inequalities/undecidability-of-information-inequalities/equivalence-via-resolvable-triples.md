# A chain of four triples tests equivalence of resolving variables

Let $X_1,X_2,Y_1,Z_1,Y_2,Z_2$ be jointly distributed countable-valued random variables with finite entropies. For each $i\in\{1,2\}$, suppose $X_i$ is almost surely a function of $Y_i$ and also of $Z_i$, and $Y_i$ and $Z_i$ are conditionally independent given $X_i$. Write $D(A,B,C)$ when each pair of the three variable positions is conditionally independent given the third. Here conditional independence means factorization of the conditional joint law into its conditional marginals at every conditioning value of positive probability. Then $X_1$ and $X_2$ are almost surely functions of one another if and only if the joint law admits an extension by countable-valued, finite-entropy variables $U_1,U_2$ such that

$$
D(Y_1,Z_1,U_1),\qquad D(Z_1,U_1,U_2),\qquad D(U_1,U_2,Y_2),\qquad D(U_2,Y_2,Z_2)
$$

all hold. Distinct variable positions may carry variables that agree almost surely.

## Depends on

- [Shannon entropy](../../entropy-and-mutual-information/shannon-entropy-and-kullback-leibler-divergence/shannon-entropy.md)
- [Conditional independence for a finite weight](../../../Probability/random-fields/conditional-independence-on-finite-configuration/cond-indep.md)

## Proof depends on

- [Three disjoint conditional independence tests characterize perfect resolvability](perfect-resolvability-three-tests.md)

## Sources

- C. T. Li, "The undecidability of conditional affine information inequalities and conditional independence implication with a binary constraint", IEEE Transactions on Information Theory 68 (2022), 7685–7701, doi:10.1109/TIT.2022.3190800; arXiv:2104.05634v4, Section V-B, equivalence test in the proof of Theorem 4, pp. 15–16.
