# Homomorphisms from a group are determined by a generating set

Let $G$ be a group, $M$ a monoid and $T\subseteq G$ a set that generates $G$ as a group. Let $f,g:G\to M$ preserve multiplication and the identity. If $f(t)=g(t)$ for every $t\in T$, then $f=g$.

## Sources

- Mathlib, [`MonoidHom.eq_of_eqOn_dense`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Algebra/Group/Subgroup/Ker.lean#L407 "MonoidHom.eq_of_eqOn_dense").
