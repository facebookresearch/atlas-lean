# The Rees module of an ideal filtration

Let $I$ be an ideal in a commutative ring $A$ with identity, $M$ an $A$-module, and $(F_n)_{n\geq0}$ a sequence of submodules of $M$ with $IF_n\subseteq F_{n+1}\subseteq F_n$ for all $n\geq0$ (an $I$-filtration, except that $F_0=M$ is not required here). Write $t$ for a degree-one indeterminate. The Rees algebra
of $I$ and the Rees module of the filtration are, respectively,

$$
\mathcal R(I)=\bigoplus_{n\geq0} I^n t^n,\qquad
\mathcal R(F)=\bigoplus_{n\geq0} F_n t^n.
$$

The first is a graded subalgebra of $A[t]$, with degree-zero part $A$.
In the second, a scalar $at^i$ with $a\in I^i$ acts on $xt^j$ with $x\in F_j$
by sending it to $(ax)t^{i+j}$. Elements of both direct sums have only finitely many nonzero components.

## Sources

- Allen Altman and Steven Kleiman, *A Term of Commutative Algebra*, [September 3, 2012 version](https://web.mit.edu/18.705/www/12Nts.pdf), §20.16, p. 105.
- Formal statement: [Ideal.Filtration.submodule](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/RingTheory/Filtration.lean#L239 "Ideal.Filtration.submodule").
- For the scalar algebra in that definition, see [the Rees algebra of the ideal](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/RingTheory/ReesAlgebra.lean#L38 "reesAlgebra").
