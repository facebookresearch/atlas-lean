# Multivariate polynomial evaluation as a sum over the support

Let $g:R\to S$ be a unital homomorphism of commutative semirings, $I$ a finite set and $(a_i)_{i\in I}$ a family in $S$. For $f\in R[X_i:i\in I]$, write $c_d$ for the coefficient of $\prod_{i\in I}X_i^{d_i}$ and $\operatorname{supp}(f)=\{d\in\mathbb N^I:c_d\ne 0\}$. The value of $f$ with coefficients mapped by $g$ and variables sent to the $a_i$ is

$$
\sum_{d\in\operatorname{supp}(f)} g(c_d)\prod_{i\in I} a_i^{d_i}.
$$

Zeroth powers and empty products are $1$, and the empty sum is $0$.

## Sources

- Mathlib, [`MvPolynomial.eval₂_eq'`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Algebra/MvPolynomial/Eval.lean#L75 "MvPolynomial.eval₂_eq'").
