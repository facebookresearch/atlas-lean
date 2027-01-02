# Derivations of a binomial plane curve

Let $k$ be a commutative ring, let $n,q\ge1$ be integers, and let $A=k[x,y]/(x^n-y^q)$. We write $x,y$ also for the classes in $A$.

1. $A$ is a free module over $k[y]$ with basis $1,x,\ldots,x^{n-1}$ and a free module over $k[x]$ with basis $1,y,\ldots,y^{q-1}$. The elements $x$ and $y$ are not zero divisors in $A$.
2. The map $\delta\mapsto(\delta(x),\delta(y))$ is a bijection from the $k$-derivations of $A$ onto the pairs $(u,v)\in A^2$ with $n\,x^{n-1}u=q\,y^{q-1}v$. The derivation that belongs to $(u,v)$ is written $u\partial_x+v\partial_y$: it sends the class of $f\in k[x,y]$ to the class of $\frac{\partial f}{\partial x}u+\frac{\partial f}{\partial y}v$.
3. If $n$ and $q$ are invertible in $k$, then $\operatorname{Der}_k(A)$ is generated as an $A$-module by

    $$
    q\,x\,\partial_x+n\,y\,\partial_y,\qquad q\,y^{q-1}\partial_x+n\,x^{n-1}\partial_y .
    $$

4. If $q$ is invertible in $k$ and $n=0$ in $k$, then $\operatorname{Der}_k(A)=A\,\partial_x$.

## Depends on

- [Commutative ring with identity](../../../../../Algebra/rings-and-fields/commutative-ring-with-identity.md)
- [Quotient ring of a commutative ring by an ideal](../../../../commutative-rings/ideals-and-ideal-operations/quotient-ring.md)
- [A relative derivation with values in a semimodule](../../differentials-and-infinitesimal-lifting/derivations-and-square-zero-lifts/relative-derivation.md), with values in $A$ itself

## Proof depends on

- The classes of $1,z,\dots,z^{d-1}$ are a basis of $R[z]/(g)$ over $R$ for a monic polynomial $g$ of degree $d$ over a commutative ring $R$ (`AdjoinRoot.powerBasis'` in Mathlib), for the two bases in item 1, with $R=k[y]$ and $R=k[x]$
- [Uniqueness of quotient and remainder for a monic divisor](../../../../../Algebra/polynomials/univariate-polynomial-arithmetic/monic-division-uniqueness.md), for the division by $x^n-y^q$, which is monic in $x$ over $k[y]$, and by $y^q-x^n$, which is monic in $y$ over $k[x]$

## Expansion

Compare the generators with those in the classification cited below.

## Sources

- María de la Paz Tirado Hernández, *Integrable derivations in the sense of Hasse-Schmidt for some binomial plane curves*, *Rendiconti del Seminario Matematico della Università di Padova* **145** (2021), 53–71, [doi:10.4171/RSMUP/49](https://doi.org/10.4171/RSMUP/49); in [arXiv:1807.10502v1](https://arxiv.org/pdf/1807.10502v1), Proposition 2.1, p. 4: background, for the generators.
- The statement for an arbitrary commutative ring $k$ and its proof are derived here.
