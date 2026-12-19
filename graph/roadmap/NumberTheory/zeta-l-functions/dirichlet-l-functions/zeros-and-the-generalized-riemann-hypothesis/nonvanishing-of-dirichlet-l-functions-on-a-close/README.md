# Nonvanishing of Dirichlet L-functions on a closed half-plane

Let $N$ be a positive integer and $\chi$ a complex Dirichlet character modulo $N$. Write $L(s,\chi)$ for its Dirichlet L-function; the principal character takes one on units and zero on nonunits. If $s\in\mathbb C$ satisfies $\Re(s)\ge1$ and either $\chi$ is nonprincipal or $s\ne1$, then $L(s,\chi)\ne0$. This assertion makes no claim about the principal character at $s=1$.

## Idea

An Euler product is useful in the open half-plane of absolute convergence, but does not by itself give the boundary line. Keeping the case $\Re(s)=1$ is the strength of this statement.

## Statements

- [No Dirichlet L-zero at real part at least one](no-dirichlet-l-zero-at-real-part-at-least-one.md) — `DirichletCharacter.LFunction_ne_zero_of_one_le_re`.

## In Mathlib

- [`EulerProduct.eulerProduct_tprod`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/NumberTheory/EulerProduct/Basic.lean#L225 "EulerProduct.eulerProduct_tprod") — The absolutely convergent Euler product for multiplicative coefficients.
