# Uniformity on a given number of values is expressible with one fair bit

For every integer $k\ge2$, the requirement that a variable be uniform on exactly $k$ values can be written as finitely many conditional independence statements involving one fixed uniform bit and auxiliary variables.

Random variables are discrete (countably many values) with finite entropies, and entropies are in bits: a discrete random tuple with distribution $p$ has entropy $H = -\sum_x p(x) \log_2 p(x)$, which for a finitely supported $p$ is the [Shannon entropy](../../entropy-and-mutual-information/shannon-entropy-and-kullback-leibler-divergence/shannon-entropy.md) of $p$. For such jointly distributed $V_0, \dots, V_N$ and $A \subseteq \{0, \dots, N\}$ write $V_A$ for the subtuple $(V_i)_{i \in A}$, and let $I(V_A; V_B \mid V_C) = H(V_{A \cup C}) + H(V_{B \cup C}) - H(V_{A \cup B \cup C}) - H(V_C)$, with $H(V_\emptyset) = 0$, be the conditional mutual information; for finitely supported variables it is the [conditional mutual information of a finite joint law](../../entropy-and-mutual-information/conditional-mutual-information/finite-conditional-mutual-information.md), and its vanishing is [conditional independence](../../../Probability/random-fields/conditional-independence-on-finite-configuration/cond-indep.md). The sets need not be disjoint; $I(V_A; V_A \mid V_C) = 0$ says that $V_A$ is almost surely a function of $V_C$. A variable is *uniform on exactly $k$ values* when its set of values of positive probability has $k$ elements, each of probability $1/k$.

**Theorem (Li).** For every integer $k \ge 2$ there are an integer $l \ge 0$ and finitely many triples $(A_j, B_j, C_j)$ of subsets of $\{0, 1, \dots, l + 1\}$ with the following property. Let $Y$ and $B$ be jointly distributed discrete random variables with finite entropies, with $B$ uniform on exactly $2$ values. Then $Y$ is uniform on exactly $k$ values if and only if the joint law of $(Y, B)$ admits an extension by discrete random variables $U_1, \dots, U_l$ with finite entropies such that, with $V_0 = Y$, $V_1 = B$ and $V_{i+1} = U_i$ for $1 \le i \le l$, every $I(V_{A_j}; V_{B_j} \mid V_{C_j})$ vanishes.

## Depends on

- [Shannon entropy](../../entropy-and-mutual-information/shannon-entropy-and-kullback-leibler-divergence/shannon-entropy.md)
- [Conditional independence for a finite weight](../../../Probability/random-fields/conditional-independence-on-finite-configuration/cond-indep.md)
- [Conditional mutual information of a finite joint law](../../entropy-and-mutual-information/conditional-mutual-information/finite-conditional-mutual-information.md)

## Proof depends on

- [Equal uniform support sizes can be tested by two triples](uniform-support-size-equality.md)
- [Multiplication of uniform support sizes can be tested by independent copies](uniform-support-size-product.md)
- [Comparison of uniform support sizes can be tested](uniform-support-size-comparison.md)

## Sources

- C. T. Li, "The undecidability of conditional affine information inequalities and conditional independence implication with a binary constraint", IEEE Transactions on Information Theory 68 (2022), no. 12, 7685–7701, https://doi.org/10.1109/TIT.2022.3190800 (not read; unverified); arXiv:2104.05634v4, https://arxiv.org/abs/2104.05634v4: Section V-A, proof of Theorem 2, the predicates UNIF=, PROD and POW (p. 13), equation (8) and the two sentences after it (p. 14).
