# Every derivation of a binomial plane curve with invertible exponents has an infinite integral

Let $k$ be a commutative ring in which the integers $n,q\ge1$ are invertible, and let $A=k[x,y]/(x^n-y^q)$. Then every $k$-derivation of $A$ has an infinite integral: $\operatorname{IDer}_k(A;\infty)=\operatorname{Der}_k(A)$.

An infinite integral of $q\,x\,\partial_x+n\,y\,\partial_y$ is given by $X=x(1+T)^q$ and $Y=y(1+T)^n$.

## Depends on

- [Extending a fixed sequence and integrating a derivation](../hasse-schmidt-integrability-and-leaps/integrals-of-sequences.md)
- [Derivations of a binomial plane curve](derivations-of-a-binomial-plane-curve.md)

## Proof depends on

- [Derivations of a binomial plane curve](derivations-of-a-binomial-plane-curve.md), items 1 and 3
- [Integrals on a binomial plane curve as solutions of the curve equation](integrals-as-solutions-of-the-curve-equation.md)
- [Logarithmic subgroups and integrable first-component submodules](../hasse-schmidt-integrability-and-leaps/integrable-submodules.md)

## Expansion

A good expansion treats the second generator $q\,y^{q-1}\partial_x+n\,x^{n-1}\partial_y$ on its own. With $\deg x=q$ and $\deg y=n$ the obstruction at each length is homogeneous of a degree in which $A/(x^{n-1},y^{q-1})$ vanishes.

## Sources

- María de la Paz Tirado Hernández, *Integrable derivations in the sense of Hasse-Schmidt for some binomial plane curves*, *Rendiconti del Seminario Matematico della Università di Padova* **145** (2021), 53–71, [doi:10.4171/RSMUP/49](https://doi.org/10.4171/RSMUP/49); in [arXiv:1807.10502v1](https://arxiv.org/pdf/1807.10502v1), Proposition 2.1, p. 4: background, for the case that $p$ divides neither exponent.
- The statement for an arbitrary commutative ring $k$ and its proof are derived here.
