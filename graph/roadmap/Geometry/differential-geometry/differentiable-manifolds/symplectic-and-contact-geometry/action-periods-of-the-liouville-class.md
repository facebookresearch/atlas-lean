# Action periods of the Liouville class

On a Lagrangian submanifold of a cotangent bundle, such as an invariant torus of an integrable system, the action $\oint p\cdot dq$ around a piecewise $C^1$ closed curve depends only on the curve's homology class, so the quantum condition $\oint p\cdot dq\in h\mathbb Z$ is a statement about the torus, not about coordinates.

Let $Q$ be a smooth manifold of dimension $n\ge1$, $M=T^*Q$ with its Liouville one-form $\lambda$ (in canonical coordinates $\lambda=\sum_ip_i\,dq^i$) and symplectic form $\omega=d\lambda$. Let $\Lambda\subset M$ be an embedded $n$-dimensional submanifold with $\omega|_\Lambda=0$ (Lagrangian). Then:

1. for piecewise $C^1$ closed curves $\gamma_0,\gamma_1$ in $\Lambda$ whose difference is the boundary of a piecewise smooth singular $2$-chain in $\Lambda$,

    $$\oint_{\gamma_0}\lambda=\oint_{\gamma_1}\lambda ;$$

2. integration extends additively to piecewise smooth $1$-cycles: $[\sum_j n_j\gamma_j]\mapsto\sum_j n_j\int_{\gamma_j}\lambda$ is a well-defined homomorphism $H_1(\Lambda;\mathbb Z)\to\mathbb R$. This formulation also applies when $\Lambda$ is disconnected;
3. if $\Lambda$ is diffeomorphic to the torus $T^n$ and piecewise $C^1$ closed curves $\gamma_1,\dots,\gamma_n$ represent a basis of $H_1(\Lambda;\mathbb Z)\cong\mathbb Z^n$, then for $h>0$ the condition $\oint_\gamma\lambda\in h\mathbb Z$ for every piecewise $C^1$ closed curve $\gamma$ in $\Lambda$ holds if and only if $\oint_{\gamma_k}\lambda\in h\mathbb Z$ for $k=1,\dots,n$.

The equality in item 1 also holds for any two piecewise $C^1$ closed curves in $\Lambda$ with the same class in $H_1(\Lambda;\mathbb Z)$.

## Depends on

- [Canonical symplectic structure on a cotangent bundle](symplectic-and-contact-topology/linear-and-local-symplectic-geometry/canonical-symplectic-structure-on-cotangent-bundle.md)
- [Lagrangian submanifolds and graphs of symplectomorphisms](symplectic-and-contact-topology/linear-and-local-symplectic-geometry/lagrangian-submanifold.md)
- [Smooth one-forms](weinstein-conjecture/one-form.md)
- [Exterior derivative of a one-form](weinstein-conjecture/is-exterior-derivative.md)
- [Singular chain complex functor](../../../../Topology/algebraic-topology/homology-cohomology/singular-chain-complex-functor.md)
- [Integral singular homology](../../../../Topology/algebraic-topology/homology-cohomology/hurewicz-theorem/integral-homology.md)

## Proof depends on

- [The Liouville class of a Lagrangian immersion](liouville-class-of-a-lagrangian-immersion.md), for closedness after pullback by the inclusion
- [Smooth Singular Chains](../differential-forms-and-integration/smooth-manifold-singular-models/smooth-singular-chains.md), for the chain model before passing to ordinary homology
- [Smooth Singular Inclusion](../differential-forms-and-integration/smooth-manifold-singular-models/smooth-singular-inclusion.md), for the comparison map on simplices
- Still needed over $\mathbb Z$: after compatible subdivision, the inclusion of smooth singular chains into continuous singular chains must induce an isomorphism on $H_1$. Compare piecewise $C^1$ loops with smooth cycles representing the same integral class and check equality of their periods.
- [Detecting and prescribing real cohomology classes by their periods](../differential-forms-and-integration/periods-of-differential-forms/detecting-and-prescribing-periods.md), for smooth representatives and the real period pairing
- [De Rham's theorem](../differential-forms-and-integration/compactly-supported-forms-and-duality/de-rham-cohomology/de-rham-theorem.md), for integration and the cochain identity on smooth simplices
- [First homology is the abelianized fundamental group](../../../../Topology/algebraic-topology/homology-cohomology/hurewicz-theorem/hurewicz-h1-abelianization.md), for the first homology calculation on a torus

## Expansion

- Define the line integral on a continuous piecewise $C^1$ path by integrating the pulled-back form on each member of a finite subdivision. Treat the closed curves in the period test with this regularity. Check invariance under refinement, including the identification of a subdivided loop with its original homology class.
- Make the passage from smooth simplices to piecewise smooth chains explicit. Use compatible subdivisions on shared faces and oriented Stokes on the resulting triangles. For paths that are only piecewise $C^1$, justify the comparison with smooth representatives without pulling back along a merely continuous simplex.
- Compare smooth and ordinary singular homology with **integer** coefficients, component by component. Check that evaluation on finite integral cycles agrees with the real period pairing after change of coefficients. Do not assume that the coefficient map is injective.
- Identify the first integral homology of the torus using the circle factors. Test the period homomorphism on a lattice basis, not just on loops independent over the reals. The condition concerns the whole torus, not a particular orbit. For the topology of compact connected regular levels in Euclidean phase space, see the [Liouville–Arnold theorem](liouville-arnold-theorem/liouville-arnold.md).
- Distinguish Einstein’s coordinate-independent condition from the separated-coordinate rule and from the later quantization condition with a Maslov correction. No such correction is part of the test here.

## Sources

- S. Bates and A. Weinstein, [*Lectures on the Geometry of Quantization*](https://math.berkeley.edu/~alanw/GofQ.pdf), Berkeley and Institut Henri Poincaré lecture notes (1992 and 1994), authors’ PDF of 9 November 2005, §3.2, pp. 28–30 (Liouville form and class), §4.1, Example 4.2, p. 37 (periods and the two-torus example), and §4.4, Definition 4.28, p. 59 (the distinct Maslov condition).
- S. Bates and A. Weinstein, [*Lectures on the Geometry of Quantization*](https://math.berkeley.edu/~alanw/), Berkeley Mathematics Lecture Notes, American Mathematical Society, 1997, print edition (not read; unverified).
- A. Einstein, [*Zum Quantensatz von Sommerfeld und Epstein*](https://assets.press.princeton.edu/books/einstein11/writings.pdf#page=32), *Verhandlungen der Deutschen Physikalischen Gesellschaft* 19 (1917), pp. 82–92 (not read; unverified). The link is to the publication list, not the article.
- A. D. Stone, [*Einstein’s Unknown Insight and the Problem of Quantizing Chaos*](https://www.eng.yale.edu/stonegroup/publications/phys_today.pdf), *Physics Today* 58 (2005), pp. 37–43, especially pp. 37–38, equations (2) and (4), for the historical comparison and the independent torus loops, not the singular-chain formulation.
