# Finite higher derivations are determined by their coefficients on polynomial variables

Let $k$ be a commutative ring with identity, let $J$ be any set, possibly empty, and let $R=k[X_j\mid j\in J]$. Let $m$ be a positive integer and let $D=(D_0,\ldots,D_m)$ and $E=(E_0,\ldots,E_m)$ be Hasse–Schmidt derivations of $R$ over $k$ of length $m$. If $D_n(X_j)=E_n(X_j)$ for every $j\in J$ and every $1\leq n\leq m$, then $D_n(f)=E_n(f)$ for every $f\in R$ and every $0\leq n\leq m$.

## Depends on

- [Commutative ring with identity](../../../../../Algebra/rings-and-fields/commutative-ring-with-identity.md)
- [Hasse–Schmidt derivations of a commutative algebra](higher-derivations.md)

## Proof depends on

- [Series maps and the group law for higher derivations](composition.md), for the truncated series-map description.

## Expansion

For an indeterminate $t$, the maps $f\mapsto\sum_{n=0}^m D_n(f)t^n$ and $f\mapsto\sum_{n=0}^m E_n(f)t^n$ are $k$-algebra maps into $R[[t]]/(t^{m+1})$. Their constant terms agree because $D_0=E_0=\mathrm{id}_R$, and their positive-degree coefficients agree on the variables by hypothesis. A $k$-algebra map out of a polynomial algebra is determined by the images of its variables, since every polynomial uses only finitely many variables. Thus the two maps agree, and comparison of coefficients through degree $m$ gives the result. For $J$ empty, the maps agree because $R=k$ and both are $k$-algebra maps.

## Sources

- M. de la Paz Tirado Hernández, [*Leaps of modules of integrable derivations in the sense of Hasse–Schmidt*](https://arxiv.org/pdf/1901.03580v1), *Journal of Pure and Applied Algebra* 224 (2020), article 106209. This is the polynomial specialization of the series-map description immediately following Definition 1.1, p. 2 of arXiv:1901.03580v1, with the arbitrary-variable polynomial algebra of §1.2, p. 7.
