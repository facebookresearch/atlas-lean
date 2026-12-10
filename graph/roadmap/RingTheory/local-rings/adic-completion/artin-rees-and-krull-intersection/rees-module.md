# The Rees module of an ideal filtration

Let $(F_n)_{n\geq0}$ be an $I$-filtration of an $A$-module $M$, for an ideal $I$ in a
commutative ring $A$ with identity. Write $t$ for a degree-one indeterminate. The Rees algebra
of $I$ and the Rees module of the filtration are, respectively,

$$
\mathcal R(I)=\bigoplus_{n\geq0} I^n t^n,\qquad
\mathcal R(F)=\bigoplus_{n\geq0} F_n t^n.
$$

The first is a graded subalgebra of $A[t]$, with degree-zero part $A$.
In the second, a scalar $at^i$ with $a\in I^i$ acts on $xt^j$ with $x\in F_j$
by sending it to $(ax)t^{i+j}$. Elements of both direct sums have only finitely many nonzero components.

## Depends on

- [Ideal filtrations and the adic filtration](ideal-filtration.md)
- [Polynomials in one variable over a semiring](../../../../Algebra/polynomials/univariate-polynomial-arithmetic/polynomial-ring.md)

## Sources

- Allen Altman and Steven Kleiman, *A Term of Commutative Algebra*, [September 3, 2012 version](https://web.mit.edu/18.705/www/12Nts.pdf), §20.16, p. 105.
