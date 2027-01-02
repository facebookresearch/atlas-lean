# Prescribing the coefficients of an infinite higher derivation on polynomial variables

Let $k$ be a commutative ring with identity, let $J$ be any set, possibly empty, and let $R=k[X_j\mid j\in J]$. For every family of elements $a_{j,n}\in R$ indexed by $j\in J$ and positive integers $n$, there exists an infinite Hasse–Schmidt derivation $E=(E_n)_{n\geq 0}$ of $R$ over $k$ such that $E_n(X_j)=a_{j,n}$ for every $j\in J$ and every $n\geq 1$. There is no finiteness restriction on the family.

## Depends on

- [Commutative ring with identity](../../../../../Algebra/rings-and-fields/commutative-ring-with-identity.md)
- [Hasse–Schmidt derivations of a commutative algebra](higher-derivations.md)

## Proof depends on

- [Series maps and the group law for higher derivations](composition.md), for the series-map description.
- [Semirings and formal power series on a free monoid](../../../../../TheoryOfComputation/automata-and-formal-languages/tree-weighted-and-data-automata/weighted-automata-and-rational-series/part-01/semirings-and-formal-power-series.md), for the Cauchy product in one variable.

## Expansion

Let $t$ be an indeterminate. Evaluate polynomials at the series $X_j+\sum_{n\geq 1}a_{j,n}t^n$ to obtain a $k$-algebra homomorphism $\Phi:R\to R[[t]]$. Each polynomial uses only finitely many variables, so this evaluation is defined even when $J$ is infinite. Taking constant terms sends each variable back to itself and fixes $k$, so the constant term of $\Phi(f)$ is $f$ for every $f\in R$.

For every $n\geq 0$ and $f\in R$, let $E_n(f)$ be the coefficient of $t^n$ in $\Phi(f)$. The maps $E_n$ are $k$-linear and $E_0=\mathrm{id}_R$. For $f,g\in R$, multiplicativity of $\Phi$ and the Cauchy product give

$$
E_n(fg)=\sum_{r=0}^{n}E_r(f)E_{n-r}(g).
$$

Thus $E$ is an infinite Hasse–Schmidt derivation, and its coefficients on the variables are the prescribed ones.

## Sources

- M. de la Paz Tirado Hernández, [*Leaps of modules of integrable derivations in the sense of Hasse–Schmidt*](https://arxiv.org/pdf/1901.03580v1), *Journal of Pure and Applied Algebra* 224 (2020), article 106209. The construction uses Definition 1.1 and the series-map description immediately after it, p. 2 of arXiv:1901.03580v1, for the arbitrary-variable polynomial algebra in §1.2, p. 7. It makes explicit the generator choices in the polynomial lifting used for Corollary 1.21.
