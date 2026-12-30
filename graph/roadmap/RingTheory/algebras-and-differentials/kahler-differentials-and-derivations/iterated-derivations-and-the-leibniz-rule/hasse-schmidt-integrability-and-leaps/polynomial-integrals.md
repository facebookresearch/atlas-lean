# Finite higher derivations on a polynomial algebra extend indefinitely

Let $k$ be a commutative ring with identity, let $J$ be any set, possibly empty, and let $R=k[X_j\mid j\in J]$. For every positive integer $m$ and every Hasse–Schmidt derivation $D=(D_0,\ldots,D_m)$ of $R$ over $k$ of length $m$, there exists an infinite Hasse–Schmidt derivation $E=(E_n)_{n\geq 0}$ of $R$ over $k$ such that $E_n(f)=D_n(f)$ for every $f\in R$ and every $0\leq n\leq m$. Thus the extension preserves the entire finite sequence, not just its first component. No ideal-preservation condition is imposed on $E$.

## Depends on

- [Commutative ring with identity](../../../../../Algebra/rings-and-fields/commutative-ring-with-identity.md)
- [Hasse–Schmidt derivations of a commutative algebra](higher-derivations.md)
- [Extending a fixed sequence and integrating a derivation](integrals-of-sequences.md)

## Proof depends on

- [Prescribing the coefficients of an infinite higher derivation on polynomial variables](prescribing-infinite-coefficients-on-variables.md)
- [Finite higher derivations are determined by their coefficients on polynomial variables](finite-higher-derivations-determined-by-variables.md)
- [Scaling, truncating and spacing the coefficient maps](changes-of-parameter.md), for truncation.

## Expansion

The source deduces the result from the $0$-smoothness of $R$. For a direct polynomial proof, prescribe the coefficient of order $n$ on each variable $X_j$ to be $D_n(X_j)$ for $1\leq n\leq m$ and zero for $n>m$. These prescriptions give an infinite Hasse–Schmidt derivation $E$. Its truncation to length $m$ agrees with $D$ on every variable in every order through $m$, so the finite determination lemma gives equality on all of $R$. The zero prescriptions apply only to the variables: coefficients of order greater than $m$ on their products can be nonzero.

## Sources

- M. de la Paz Tirado Hernández, [*Leaps of modules of integrable derivations in the sense of Hasse–Schmidt*](https://arxiv.org/pdf/1901.03580v1), *Journal of Pure and Applied Algebra* 224 (2020), article 106209. In arXiv:1901.03580v1, §1.2, Corollary 1.21 and its proof via Theorem 1.20, p. 7; Definition 1.2, p. 2, specifies that an integral extends the given sequence by truncation.
