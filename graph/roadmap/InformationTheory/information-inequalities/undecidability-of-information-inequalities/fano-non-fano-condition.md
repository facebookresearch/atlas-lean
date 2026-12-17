# The Fano–non-Fano condition

Let $E=\{1,2,3,12,13,23,123\}$, and let $\mathbf A=(A_i)_{i\in E}$ be jointly distributed random variables with finite support. The elements of $E$ are labels; for instance, $A_{12}$ denotes a single variable, not the pair $(A_1,A_2)$. Define the two collections of triples by

$$
\mathcal D_N=\bigl\{\{1,2,12\},\{1,3,13\},\{2,3,23\},\{1,23,123\},\{2,13,123\},\{3,12,123\}\bigr\},\qquad
\mathcal D_F=\mathcal D_N\cup\bigl\{\{12,13,23\}\bigr\}.
$$

The Fano–non-Fano predicate $\operatorname{fnf}(\mathbf A)$ holds when $\operatorname{tri}(A_i,A_j,A_k)$ holds for every $\{i,j,k\}\in\mathcal D_N$, and $A_i,A_j,A_k$ are mutually independent for every three-element subset $\{i,j,k\}$ of $E$ outside $\mathcal D_F$. Here mutual independence means $A_i\perp A_j$ and $(A_i,A_j)\perp A_k$, with ordinary independence interpreted as conditional independence given a constant.

## Depends on

- [The triple recoverability and independence condition](tri-condition.md)
- [Conditional independence for a finite weight](../../../Probability/random-fields/conditional-independence-on-finite-configuration/cond-indep.md)

## Proof depends on

None.

## Sources

- C. T. Li, "Undecidability of network coding, conditional information inequalities, and conditional independence implication", IEEE Transactions on Information Theory 69 (2023), 3493–3510, doi:10.1109/TIT.2023.3247570; arXiv:2205.11461v3, Section II, equation (2), p. 4.
