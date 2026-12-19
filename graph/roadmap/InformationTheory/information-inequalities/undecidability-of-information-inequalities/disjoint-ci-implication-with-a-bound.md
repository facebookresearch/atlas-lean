# Disjoint conditional independence implication with one cardinality bound is undecidable

For every fixed $r \ge 2$, no algorithm decides whether finitely many conditional independence statements with pairwise disjoint index sets, together with the bound that one variable takes at most $r$ values, imply that two given variables are independent.

As in the source, random variables are discrete (countably many values) with finite entropies, and entropies are in bits: a discrete random tuple with distribution $p$ has entropy $H = -\sum_x p(x) \log_2 p(x)$, which for a finitely supported $p$ is the [Shannon entropy](../../entropy-and-mutual-information/shannon-entropy-and-kullback-leibler-divergence/shannon-entropy.md) of $p$. For jointly distributed such $X_1, \dots, X_n$ and $A \subseteq \{1, \dots, n\}$ write $X_A$ for the subtuple, and let $I(X_A; X_B \mid X_C) = H(X_{A \cup C}) + H(X_{B \cup C}) - H(X_{A \cup B \cup C}) - H(X_C)$, with $H(X_\emptyset) = 0$, be the conditional mutual information, which for finitely supported variables is the [conditional mutual information of a finite joint law](../../entropy-and-mutual-information/conditional-mutual-information/finite-conditional-mutual-information.md); its vanishing is [conditional independence](../../../Probability/random-fields/conditional-independence-on-finite-configuration/cond-indep.md), and $I(X_1; X_2) = I(X_{\{1\}}; X_{\{2\}} \mid X_\emptyset)$. Write $|\operatorname{supp} X_1|$ for the number of values of positive probability of $X_1$.

**Theorem (Li).** Fix an integer $r \ge 2$. It is undecidable, given $n \ge 2$, $m$ and sets $A_j, B_j, C_j \subseteq \{1, \dots, n\}$ for $j = 1, \dots, m$, pairwise disjoint for each $j$, whether all jointly distributed discrete random variables $X_1, \dots, X_n$ with finite entropies such that $I(X_{A_j}; X_{B_j} \mid X_{C_j}) = 0$ for all $j$ and $|\operatorname{supp} X_1| \le r$ satisfy $I(X_1; X_2) = 0$ (Corollary 5 of the source).

## Remarks

The source's claims beyond the statement above. With pairwise disjoint index sets, the implication problem is decidable when every variable has a cardinality bound; Corollary 5 shows that a bound on a single variable already makes it undecidable, while the problem with no cardinality bound is listed as open in the source (introduction, pp. 1–3, and Table I, p. 3, which credits the decidable case to Niepert). Other pages state these related results: the conditional independence implication problem with no cardinality bound was later shown undecidable by the same author, [conditional independence implication is undecidable](conditional-independence-implication-is-undecidable.md).

## Depends on

- [Shannon entropy](../../entropy-and-mutual-information/shannon-entropy-and-kullback-leibler-divergence/shannon-entropy.md)
- [Conditional independence for a finite weight](../../../Probability/random-fields/conditional-independence-on-finite-configuration/cond-indep.md)
- [Conditional mutual information of a finite joint law](../../entropy-and-mutual-information/conditional-mutual-information/finite-conditional-mutual-information.md)
- [Decidability by multi-stack machines](../../../TheoryOfComputation/computability/decidable-and-recognizable-predicates/tm2-decidable.md)

## Proof depends on

- [Conditional independence implication with one cardinality bound is undecidable](ci-implication-with-one-cardinality-bound.md)
- [Conditional independence implication reduces to disjoint statements](disjoint-ci-implication-reduction.md)
- [Three disjoint conditional independence tests characterize perfect resolvability](perfect-resolvability-three-tests.md)
- [A chain of four triples tests equivalence of resolving variables](equivalence-via-resolvable-triples.md)

## Sources

- C. T. Li, "The undecidability of conditional affine information inequalities and conditional independence implication with a binary constraint", IEEE Transactions on Information Theory 68 (2022), no. 12, 7685–7701, https://doi.org/10.1109/TIT.2022.3190800 (not read; unverified); arXiv:2104.05634v4, https://arxiv.org/abs/2104.05634v4: the introduction (pp. 1–3), Table I (p. 3), and Corollary 5 with its proof in Section V-B (p. 16).
