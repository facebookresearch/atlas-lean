# Presenting Kähler differentials by differentiating a polynomial presentation

Let $S$ be a commutative algebra over a commutative ring $R$. Fix a polynomial presentation of $S$ with generators $s_i$ indexed by a type $I$ and defining polynomials $F_j$ indexed by a type $J$. The $S$-module of relative Kähler differentials, representing $R$-derivations from $S$, has the induced presentation with generators $ds_i$ and, for each $j\in J$, the relation $\sum_{i\in I}(\partial F_j/\partial X_i)(s)\,ds_i=0$. Here $X_i$ is the variable for $s_i$, evaluation substitutes all the generators, and each sum has finite support.

## Sources

- Mathlib, [`Algebra.Presentation.differentials`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Algebra/Module/Presentation/Differentials.lean#L196 "Algebra.Presentation.differentials").
