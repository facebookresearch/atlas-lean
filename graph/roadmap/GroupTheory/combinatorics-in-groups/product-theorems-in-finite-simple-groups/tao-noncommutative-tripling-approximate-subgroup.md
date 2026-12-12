# Tao's non-commutative tripling-to-approximate-subgroup theorem

If a finite nonempty subset $A$ of a group $G$ has bounded tripling $|A^3| \le K |A|$ ($K \ge 1$), then every signed product $A^{\epsilon_1} \cdots A^{\epsilon_m}$ has size $K^{O_m(1)} |A|$, and for $\tilde{A} = A \cup A^{-1} \cup \{1\}$ the set $H = \tilde{A}^3$ is an $O(K^{O(1)})$-approximate subgroup containing $A$.

The following holds for every group $G$, every real $K \ge 1$, and every finite nonempty subset $A \subseteq G$ satisfying the small-tripling bound $|A^3| \le K |A|$. Let $\tilde{A} := A \cup A^{-1} \cup \{1\}$. Then:

1. For every integer $m \ge 1$ and all signs $\epsilon_1, \dots, \epsilon_m \in \{-1, +1\}$, $|A^{\epsilon_1} \cdots A^{\epsilon_m}| \le K^{O_m(1)} |A|$, where the implied constants depend only on $m$.
2. The set $H := \tilde{A}^3$ is an $O(K^{O(1)})$-approximate subgroup of $G$ (meaning $H^{-1} = H$ and $H \cdot H \subseteq X \cdot H$ for a symmetric set $X \subseteq H^2$ with $|X| = O(K^{O(1)})$) containing $A$, of cardinality $|H| \le K^{O(1)} |A|$.

## Depends on

None.

## Proof depends on

None.

## Remarks

Tripling $|A^3| \le K|A|$ cannot be weakened to doubling $|A^2| \le K|A|$ in general non-abelian groups, as recorded at [Small doubling does not imply small tripling](../../../Combinatorics/additive-combinatorics/sumsets-inverse-theorems/small-doubling-and-small-tripling/small-doubling-implies-small-tripling-re.md).

## Sources

- T. Tao, *Product set estimates for non-commutative groups*, Combinatorica 28(5) (2008), 547–594, Theorem 3.9 and Corollary 3.11, [DOI: 10.1007/s00493-008-2271-7](https://doi.org/10.1007/s00493-008-2271-7).
