# Equivariant quasi-isometry for cocompact lattices in hyperbolic 3-space

**Lemma (Morris, §15.2, p. 310, equation (15.2.1)).** Let $\mathrm{PSO}(1,3)$ denote the identity component of the [projective indefinite orthogonal group](../../../../Geometry/metric-geometry/hyperbolic-geometry/mostow-rigidity-theorem/po.md) $\mathrm{PO}(1,3)$, acting on real hyperbolic $3$-space $\mathbb{H}^3$ as its group of orientation-preserving isometries. Let $\Gamma_1$ and $\Gamma_2$ be cocompact lattices in $\mathrm{PSO}(1,3)$, acting on $\mathbb{H}^3$ by restriction of this standard action. Given a group isomorphism $\rho:\Gamma_1\to\Gamma_2$, there is a quasi-isometry $f:\mathbb{H}^3\to\mathbb{H}^3$ such that

$$
f(\gamma x)=\rho(\gamma)f(x)\qquad(\gamma\in\Gamma_1,\ x\in\mathbb{H}^3).
$$

Here a quasi-isometry means that, for the hyperbolic distance $d$ on $\mathbb{H}^3$, there are constants $L\ge 1$ and $C\ge 0$ such that for all $x,y\in\mathbb{H}^3$,

$$
L^{-1}d(x,y)-C\le d(f(x),f(y))\le Ld(x,y)+C,
$$

and every point of $\mathbb{H}^3$ is at distance at most $C$ from some point of $f(\mathbb{H}^3)$. Continuity of $f$ is not required.

Cocompactness makes each lattice quasi-isometric to $\mathbb{H}^3$. The equivariance identity is the additional compatibility with the specified isomorphism that is used in the boundary argument.

## Depends on

- [Lattices in locally compact and Lie groups](lattices-in-locally-compact-and-lie-groups.md)
- [Isomorphism of groups](../../../../GroupTheory/group-basics/homomorphisms-and-isomorphism-theorems/group-isomorphism.md)
- [Projective indefinite orthogonal group](../../../../Geometry/metric-geometry/hyperbolic-geometry/mostow-rigidity-theorem/po.md)

## Sources

- Dave Witte Morris, *Introduction to Arithmetic Groups*, Deductive Press, 2015, §15.2, p. 310, equation (15.2.1) and the paragraph introducing it; §6.5(i), p. 127, (6.5.3), for the projective orthogonal group and its action; §10.1, p. 204, Definition 10.1.3, for the large-distance and coarse-surjectivity conditions. [Publisher PDF](https://deductivepress.ca/IntroArithGrps-FINAL.pdf).
