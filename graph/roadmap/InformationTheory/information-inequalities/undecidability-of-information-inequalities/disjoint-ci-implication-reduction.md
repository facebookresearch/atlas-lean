# Conditional independence implication reduces to disjoint statements

Every conditional independence implication, with possibly overlapping index sets, is equivalent to one whose statements have pairwise disjoint index sets, and the second is computable from the first in polynomial time.

As in the source, random variables are discrete (countably many values) with finite entropies. For jointly distributed such $X_1, \dots, X_n$ and $A \subseteq \{1, \dots, n\}$ write $X_A$ for the subtuple, and $I(X_A; X_B \mid X_C)$ for the conditional mutual information $H(X_{A \cup C}) + H(X_{B \cup C}) - H(X_{A \cup B \cup C}) - H(X_C)$, with $H(X_\emptyset) = 0$ and $H$ the entropy in bits (for finitely supported variables, the [Shannon entropy](../../entropy-and-mutual-information/shannon-entropy-and-kullback-leibler-divergence/shannon-entropy.md)), which for finitely supported variables is the [conditional mutual information of a finite joint law](../../entropy-and-mutual-information/conditional-mutual-information/finite-conditional-mutual-information.md) and whose vanishing is [conditional independence](../../../Probability/random-fields/conditional-independence-on-finite-configuration/cond-indep.md). Given $n$, $m$ and sets $A_j, B_j, C_j \subseteq \{1, \dots, n\}$ for $j = 0, \dots, m$, the *implication* $\bigwedge_{j=1}^{m} \bigl(I(X_{A_j}; X_{B_j} \mid X_{C_j}) = 0\bigr) \Rightarrow I(X_{A_0}; X_{B_0} \mid X_{C_0}) = 0$ *holds* when every jointly distributed $X_1, \dots, X_n$ as above satisfying the premises satisfies the conclusion.

**Theorem (Li).** For any $n$, $m$ and sets $A_j, B_j, C_j \subseteq \{1, \dots, n\}$, $j = 0, \dots, m$, not necessarily disjoint, there are $\tilde n$, $\tilde m$ and sets $\tilde A_j, \tilde B_j, \tilde C_j \subseteq \{1, \dots, \tilde n\}$, $j = 0, \dots, \tilde m$, with $\tilde A_j$, $\tilde B_j$, $\tilde C_j$ pairwise disjoint for each $j$, such that the implication for the sets $A_j, B_j, C_j$ over $n$ variables holds if and only if the implication for the sets $\tilde A_j, \tilde B_j, \tilde C_j$ over $\tilde n$ variables holds. Moreover, the sets $\tilde A_j, \tilde B_j, \tilde C_j$ can be computed from the given ones in time [polynomial](../../../TheoryOfComputation/complexity-classes/the-classes-p-np-and-conp/is-poly-time.md) in $n+m$ when the input specifies $n,m$ and all $m+1$ triples $(A_j,B_j,C_j)$ by three $n$-bit incidence vectors per triple. This includes the conclusion $j=0$ even when there are no premises ($m=0$). This dense-encoding bound follows from the construction in the proof of Theorem 4 of the source.

## Remarks

The source's claims beyond the statement above. Since a disjoint implication is a special case, the implication problems with and without disjointness are Turing equivalent (footnote 2 on p. 2, and the introduction of Section V on p. 12). The construction does not constrain the original variables directly. Each $X_i$ is encoded by a pair of representing variables $(Y_i, Z_i)$ of which $X_i$ is the common part: $X_i$ is almost surely a function of $Y_i$ and of $Z_i$, and $Y_i$ and $Z_i$ are conditionally independent given $X_i$. The new variables are three copies of these pairs together with auxiliary variables. Disjoint statements force the pairs to be perfectly resolvable and the three copies of each $X_i$ to be functions of one another, and further disjoint statements make each $Y_i$ conditionally independent of all the other representing variables given $Z_i$, and each $Z_i$ likewise given $Y_i$ (this loses nothing, since $Y_i = Z_i = X_i$ satisfies it). Each original statement $I(X_A; X_B \mid X_C) = 0$, the conclusion included, then becomes the disjoint statement $I(Y_A; Y_{B + n} \mid Y_{C + 2n}) = 0$ on representatives of the three copies, where $B + n = \{b + n : b \in B\}$. A functional dependence, $X_A$ almost surely a function of $X_C$, which is the statement $I(X_A; X_A \mid X_C) = 0$, is thus expressed by disjoint statements about the representing variables, not about the original ones (proof of Theorem 4, pp. 15–16).

## Depends on

- [Shannon entropy](../../entropy-and-mutual-information/shannon-entropy-and-kullback-leibler-divergence/shannon-entropy.md)
- [Conditional independence for a finite weight](../../../Probability/random-fields/conditional-independence-on-finite-configuration/cond-indep.md)
- [Conditional mutual information of a finite joint law](../../entropy-and-mutual-information/conditional-mutual-information/finite-conditional-mutual-information.md)
- [Polynomial-time computable functions](../../../TheoryOfComputation/complexity-classes/the-classes-p-np-and-conp/is-poly-time.md)

## Proof depends on

- [Three disjoint conditional independence tests characterize perfect resolvability](perfect-resolvability-three-tests.md)
- [A chain of four triples tests equivalence of resolving variables](equivalence-via-resolvable-triples.md)

## Sources

- C. T. Li, "The undecidability of conditional affine information inequalities and conditional independence implication with a binary constraint", IEEE Transactions on Information Theory 68 (2022), no. 12, 7685–7701, https://doi.org/10.1109/TIT.2022.3190800 (not read; unverified); arXiv:2104.05634v4, https://arxiv.org/abs/2104.05634v4: footnote 2 (p. 2), the introduction of Section V (p. 12), and Theorem 4 with its proof in Section V-B (pp. 15–16).
