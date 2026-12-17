# Positive intersection knapsack

Fix a finite generating set of a group $H$. An instance of $\mathrm{KP}^+(H)$ consists of a finite expression $e_1\cdots e_n$ and a set $L\subseteq\{0,\ldots,n\}^2$. Each factor is either a constant $h_i\in H$ or a power $h_i^{x_i}$, where the exponent variables at the power positions are pairwise distinct. The constants and bases are given as words in the generators and their inverses. For an assignment of nonnegative integers to the exponent variables, let $p_i$ be the value of the first $i$ factors and let $p_0=1_H$. The instance is accepted exactly when some assignment gives $p_n=1_H$ and $p_i=p_j$ for every $(i,j)\in L$. There are no disjointness constraints.

## Depends on

- [Group](../../../group-basics/group.md)
- [Knapsack problem for a finitely generated group](knapsack-problem-for-a-group.md)

## Proof depends on

None.

## Sources

- P. Bergsträßer, M. Ganardi and G. Zetzsche, "A characterization of wreath products where knapsack is decidable", STACS 2021, LIPIcs 187 (2021), article 11, doi:10.4230/LIPIcs.STACS.2021.11; arXiv:2101.06132v1, Section 3, definition of the positive intersection knapsack problem before Theorem 3.1.
