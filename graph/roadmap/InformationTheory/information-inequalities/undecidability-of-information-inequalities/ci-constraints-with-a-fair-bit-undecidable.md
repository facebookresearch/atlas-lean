# Conditional independence constraints with one fair bit are undecidable

No algorithm decides whether finitely many conditional independence statements can hold together with one of the variables being a fair coin.

As in the source, random variables are discrete (countably many values) with finite entropies, and entropies are in bits: a discrete random tuple with distribution $p$ has entropy $H = -\sum_x p(x) \log_2 p(x)$, which for a finitely supported $p$ is the [Shannon entropy](../../entropy-and-mutual-information/shannon-entropy-and-kullback-leibler-divergence/shannon-entropy.md) of $p$. For jointly distributed such $X_1, \dots, X_n$ and $A \subseteq \{1, \dots, n\}$ write $X_A$ for the subtuple, and let

$$
I(X_A; X_B \mid X_C) = H(X_{A \cup C}) + H(X_{B \cup C}) - H(X_{A \cup B \cup C}) - H(X_C),
$$

with $H(X_\emptyset) = 0$, be the conditional mutual information, which for finitely supported variables is the [conditional mutual information of a finite joint law](../../entropy-and-mutual-information/conditional-mutual-information/finite-conditional-mutual-information.md); $I(X_A; X_B \mid X_C) = 0$ says that $X_A$ and $X_B$ are [conditionally independent](../../../Probability/random-fields/conditional-independence-on-finite-configuration/cond-indep.md) given $X_C$. The sets $A_j$, $B_j$, $C_j$ below need not be disjoint.

**Theorem (Li).** It is undecidable, given $n$, $m$ and $A_j, B_j, C_j \subseteq \{1, \dots, n\}$ for $j = 1, \dots, m$, whether there are jointly distributed discrete random variables $X_1, \dots, X_n$ with finite entropies such that $I(X_{A_j}; X_{B_j} \mid X_{C_j}) = 0$ for all $j$ and $X_1$ is uniformly distributed on two values (Theorem 2 of the source).

## Remarks

Other pages state the consequences for implication problems: [conditional independence implication with one cardinality bound is undecidable](ci-implication-with-one-cardinality-bound.md), also for [pairwise disjoint statements](disjoint-ci-implication-with-a-bound.md), and the affine forms of [affine entropic undecidability](affine-entropic-constraints-are-undecidable.md) (its Corollaries 6 and 7).

## Depends on

- [Shannon entropy](../../entropy-and-mutual-information/shannon-entropy-and-kullback-leibler-divergence/shannon-entropy.md)
- [Conditional independence for a finite weight](../../../Probability/random-fields/conditional-independence-on-finite-configuration/cond-indep.md)
- [Conditional mutual information of a finite joint law](../../entropy-and-mutual-information/conditional-mutual-information/finite-conditional-mutual-information.md)
- [Decidability by multi-stack machines](../../../TheoryOfComputation/computability/decidable-and-recognizable-predicates/tm2-decidable.md)

## Proof depends on

- [Conditional independence with uniformity on 2, 3, 4 or 105 values is undecidable](ci-with-fixed-size-uniformity-undecidable.md)
- [Uniformity on a given number of values is expressible with one fair bit](uniformity-on-k-values-from-a-fair-bit.md)

## Sources

- C. T. Li, "The undecidability of conditional affine information inequalities and conditional independence implication with a binary constraint", IEEE Transactions on Information Theory 68 (2022), no. 12, 7685–7701, https://doi.org/10.1109/TIT.2022.3190800 (not read; unverified); arXiv:2104.05634v4, https://arxiv.org/abs/2104.05634v4: the notation and Section II on the class of random variables (p. 3), Theorem 2 (p. 12) and its proof in Section V-A (pp. 13–14).
