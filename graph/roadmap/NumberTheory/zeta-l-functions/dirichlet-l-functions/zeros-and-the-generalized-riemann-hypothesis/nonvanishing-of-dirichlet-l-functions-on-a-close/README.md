# Nonvanishing of Dirichlet L-functions on a closed half-plane

Let $N$ be a positive integer and $\chi$ a complex Dirichlet character modulo $N$. Write $L(s,\chi)$ for its Dirichlet L-function; the principal character takes one on units and zero on nonunits. If $s\in\mathbb C$ satisfies $\Re(s)\ge1$ and either $\chi$ is nonprincipal or $s\ne1$, then $L(s,\chi)\ne0$. This assertion makes no claim about the principal character at $s=1$.

## Idea

An Euler product is useful in the open half-plane of absolute convergence, but does not by itself give the boundary line. Write $s=1+iy$ and let $\chi_0$ be the principal character. For $x>0$ the product $L(1+x,\chi_0)^3 L(1+x+iy,\chi)^4 L(1+x+2iy,\chi^2)$ has modulus at least one. If $y\ne0$ or $\chi^2\ne\chi_0$, a zero at $s$ would make the product tend to zero as $x$ decreases to zero. A nonprincipal quadratic character at $s=1$ is handled separately using positivity of the coefficients of $\zeta(s)L(s,\chi)$.

## Statements

- [No Dirichlet L-zero at real part at least one](no-dirichlet-l-zero-at-real-part-at-least-one.md) — `DirichletCharacter.LFunction_ne_zero_of_one_le_re`.

## In Mathlib

- [`EulerProduct.eulerProduct_tprod`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/NumberTheory/EulerProduct/Basic.lean#L225 "EulerProduct.eulerProduct_tprod") — The absolutely convergent Euler product for multiplicative coefficients.
