# Distance rank and local types

In a structure $A$ with unary and binary relation symbols, two distinct elements are adjacent in its **Gaifman graph** if they occur together in a binary relation, in either order. Distance logic extends first-order logic with two kinds of atoms. The binary atom $\operatorname{dist}(x,y)\leq s$ tests Gaifman distance; the unary atom $\operatorname{dist}(x,Y)<s$ asks whether some element satisfying the unary predicate $Y$ is at distance strictly less than $s$ from $x$.

The **distance rank** $(k,q)$ bounds both quantifier nesting and the radii available at each depth. Set $\rho(k,0)=1$ and, for $q>0$, set $\rho(k,q)=(13^k+1)\rho(k+1,q-1)$. At rank $(k,q)$ take Boolean combinations of ordinary atoms, distance atoms of radius at most $\rho(k,q)$, and (if $q>0$) quantified formulas whose bodies have rank $(k+1,q-1)$. Thus one more quantifier permits one more variable but a smaller radius.

For a tuple $\bar a$ of length at most $k$, its type $\mathrm{tp}_{k,q}(A,\bar a)$ consists of the formulas of this distance rank true at $\bar a$. Let $\lambda$ be the set of unary predicates with a witness within distance **at most** $\rho(k,q)$ of some entry of $\bar a$. The **local type** $\mathrm{ltp}_{k,q}(A,\bar a)$ is the type of $\bar a$ in the reduct retaining exactly these unary predicates and all binary relations. Only the vocabulary is restricted: variables can still range over the entire domain.

## Depends on

## Proof depends on

## Sources

- J. Dreier and S. Toruńczyk, “Merge-Width and First-Order Model Checking,” [STOC 2025](https://doi.org/10.1145/3717823.3718259); [arXiv:2502.18065v1](https://arxiv.org/abs/2502.18065v1), Sections 4.1–4.2 (Gaifman graph, distance atoms, rank, types and local reducts).
