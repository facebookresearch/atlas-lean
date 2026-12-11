# The cycle signs in the expansion of a determinant

Let $A=(a_{ij})_{1\le i,j\le d}$ be a matrix over $\mathbb C[[x_1,\ldots,x_d]]$. Then

$$\det(I-A)=\sum_{S\subseteq\{1,\ldots,d\}}\ \sum_{\pi\in\operatorname{Sym}(S)}(-1)^{c(\pi)}\prod_{i\in S}a_{i,\pi(i)}.$$

Here $c(\pi)$ counts the cycles on the selected set $S$, **including its fixed points as cycles of length one**. The empty selection contributes $1$. There is no cycle contribution from the unselected diagonal entries of $I$.

## Depends on

- [Leibniz formula for the determinant](../../../../LinearAlgebra/determinants-and-matrix-identities/determinants-of-matrices/leibniz-formula/det-apply.md)
- [Sign of a permutation of a finite set](../../../../GroupTheory/permutation-groups/symmetric-groups/sign-of-a-permutation/sign-of-a-permutation.md)
- [Power set of a subset of a fixed set](../../../../SetTheory/sets-functions-relations/power-set.md)

## Proof depends on

- [Leibniz formula for the determinant](../../../../LinearAlgebra/determinants-and-matrix-identities/determinants-of-matrices/leibniz-formula/det-apply.md)
- [Sign of a permutation of a finite set](../../../../GroupTheory/permutation-groups/symmetric-groups/sign-of-a-permutation/sign-of-a-permutation.md)
- [Sign of a cycle](../../../../GroupTheory/permutation-groups/symmetric-groups/sign-of-a-permutation/sign-of-a-cycle.md)
- [Every permutation of a finite set is a product of disjoint cycles in exactly one way](../../../../GroupTheory/permutation-groups/symmetric-groups/cycles-and-transpositions/disjoint-cycle-decomposition.md), for the disjoint nontrivial cycles; a selected fixed point is then counted separately.

## Expansion

Expand the determinant by permutations and select either the identity entry or the negative matrix entry in each row. Off the chosen subset only fixed points contribute. On it each cycle of length $r$ contributes $(-1)^r$ from the entries and $(-1)^{r-1}$ from its sign, giving one minus sign per cycle.

## Sources

- E. A. Bender and L. B. Richmond, [*A Multivariate Lagrange Inversion Formula for Asymptotic Calculations*](https://mathweb.ucsd.edu/~ebender/reprints/99.pdf), *Electronic Journal of Combinatorics* 5 (1998), R33, §2, equation (3) and its derivation, p. 3.
