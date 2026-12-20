# Polynomial representations of a multivariate functor

Fix a natural number $n$. For an operation $F$ taking an $n$-tuple of types to a type, a quotient-polynomial structure supplies an action of $F$ on componentwise maps, an $n$-variable polynomial $P$, and maps from $P(X)$ to $F(X)$ and back for every input tuple $X$. Call these maps abstraction and representation. Abstracting the representation of any element returns that element. For every componentwise map from $X$ to $Y$ and every element of $P(X)$, mapping in $P$ and then abstracting gives the same result as abstracting and then mapping in $F$.

## Sources

- Mathlib, [`MvQPF`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Data/QPF/Multivariate/Basic.lean#L90 "MvQPF").
