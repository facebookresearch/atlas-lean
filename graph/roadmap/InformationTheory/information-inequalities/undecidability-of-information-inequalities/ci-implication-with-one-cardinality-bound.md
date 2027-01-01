# Conditional independence implication with one cardinality bound is undecidable

For every fixed $r \ge 2$, no algorithm decides whether finitely many conditional independence statements, together with the bound that one variable takes at most $r$ values, imply that this variable is constant.

As in the source, random variables are discrete (countably many values) with finite entropies, and entropies are in bits: a discrete random tuple with distribution $p$ has entropy $H = -\sum_x p(x) \log_2 p(x)$, which for a finitely supported $p$ is the [Shannon entropy](../../entropy-and-mutual-information/shannon-entropy-and-kullback-leibler-divergence/shannon-entropy.md) of $p$. For jointly distributed such $X_1, \dots, X_n$ and $A \subseteq \{1, \dots, n\}$ write $X_A$ for the subtuple, and let $I(X_A; X_B \mid X_C) = H(X_{A \cup C}) + H(X_{B \cup C}) - H(X_{A \cup B \cup C}) - H(X_C)$, with $H(X_\emptyset) = 0$, be the conditional mutual information, which for finitely supported variables is the [conditional mutual information of a finite joint law](../../entropy-and-mutual-information/conditional-mutual-information/finite-conditional-mutual-information.md); its vanishing is [conditional independence](../../../Probability/random-fields/conditional-independence-on-finite-configuration/cond-indep.md). The sets $A_j$, $B_j$, $C_j$ need not be disjoint. Write $|\operatorname{supp} X_1|$ for the number of values of positive probability of $X_1$.

**Theorem (Li).** Fix an integer $r \ge 2$. It is undecidable, given $n$, $m$ and $A_j, B_j, C_j \subseteq \{1, \dots, n\}$ for $j = 1, \dots, m$, whether all jointly distributed discrete random variables $X_1, \dots, X_n$ with finite entropies such that $I(X_{A_j}; X_{B_j} \mid X_{C_j}) = 0$ for all $j$ and $|\operatorname{supp} X_1| \le r$ satisfy $H(X_1) = 0$ (Corollary 3 of the source).

## Remarks

The source's claims beyond the statement above. Consequently no program, given a list of conditional independence constraints, outputs the second smallest possible value of $|\operatorname{supp} X_1|$, or $1$ when $1$ is the only possible value (remark after the proof of Corollary 3, p. 15).

## Depends on

- [Shannon entropy](../../entropy-and-mutual-information/shannon-entropy-and-kullback-leibler-divergence/shannon-entropy.md)
- [Conditional independence for a finite weight](../../../Probability/random-fields/conditional-independence-on-finite-configuration/cond-indep.md)
- [Conditional mutual information of a finite joint law](../../entropy-and-mutual-information/conditional-mutual-information/finite-conditional-mutual-information.md)
- [Decidability by multi-stack machines](../../../TheoryOfComputation/computability/decidable-and-recognizable-predicates/tm2-decidable.md)

## Proof depends on

- [Conditional independence constraints with one fair bit are undecidable](ci-constraints-with-a-fair-bit-undecidable.md)
- [Equal uniform support sizes can be tested by two triples](uniform-support-size-equality.md)
- [Multiplication of uniform support sizes can be tested by independent copies](uniform-support-size-product.md)
- [Comparison of uniform support sizes can be tested](uniform-support-size-comparison.md)

## Sources

- C. T. Li, "The undecidability of conditional affine information inequalities and conditional independence implication with a binary constraint", IEEE Transactions on Information Theory 68 (2022), no. 12, 7685–7701, https://doi.org/10.1109/TIT.2022.3190800 (not read; unverified); arXiv:2104.05634v4, https://arxiv.org/abs/2104.05634v4: Corollary 3 (p. 14), its proof and the remark after it (pp. 14–15).
