# Ordered heights give ordered shape forms

Let $f$ and $g$ be smooth real-valued functions on a common open neighborhood of $0$ in $\mathbb R^2$. Assume $f\ge g$, $f(0)=g(0)=0$, and $Df(0)=Dg(0)=0$. For $u=f,g$, let $N_u$ be the unit normal field on the graph $z=u(x,y)$ with positive vertical component, and let $S_u=-dN_u$ at the origin, written in the horizontal orthonormal basis. Then for every $v\in\mathbb R^2$,

$$
\langle S_fv,v\rangle-\langle S_gv,v\rangle=\langle D^2(f-g)(0)v,v\rangle\ge 0,
$$

where $D^2(f-g)(0)$ is the Hessian matrix of the height difference.

## Depends on

- [How a changing tangent space determines the shape operator](normal-derivative.md)
- [Reading principal curvatures from second-order contact](quadratic-contact.md)
- [Orienting a smooth surface in three-space](../orientation-of-an-embedded-surface.md)

## Proof depends on

- [Surface bending seen by curves with one tangent](normal-sections.md)
- [Second-derivative test, necessary condition](../../../../../Analysis/real-functions/multivariable-calculus/taylor-expansions-and-second-derivatives/hessian-matrix/is-local-min-hessian-quadratic-nonneg.md)

## Sources

- A. Petrunin and S. Zamora Barrera, What is differential geometry?: curves and surfaces, arXiv:2012.11814v7 (2025), §12A, proof of Proposition 12.2, inequality (1), p. 105; §10D, Corollary 10.6, pp. 95–96.
