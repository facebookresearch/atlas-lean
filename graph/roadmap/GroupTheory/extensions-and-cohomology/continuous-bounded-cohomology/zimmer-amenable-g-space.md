# Zimmer-amenable G-space

A Lebesgue $G$-space $(S, \nu)$ of a locally compact second countable group $G$ is Zimmer-amenable if there exists a $G$-equivariant conditional expectation $L^\infty(G \times S) \to L^\infty(S)$ extending the pullback of $L^\infty(S)$.

**Definition.** Let $G$ be a locally compact second countable (lcsc) Hausdorff topological group equipped with its Haar measure class (that of a left Haar measure $\mu$), and let $(S, \nu)$ be a standard Borel probability space with a Borel measure-class-preserving left $G$-action (a Lebesgue $G$-space). Give $G \times S$ the product measure class and the diagonal $G$-action $g \cdot (h, s) = (gh, g s)$, and let $\mathrm{pr}_S \colon G \times S \to S$ be the projection onto the second factor.

The Lebesgue $G$-space $(S, \nu)$ is **Zimmer-amenable** (or an **amenable $G$-space**) if there exists a bounded real-linear map of norm $1$ between the spaces of real-valued essentially bounded functions (for $\mu\times\nu$ and for $\nu$)

$$
M \colon L^\infty(G \times S) \longrightarrow L^\infty(S)
$$

which is positive ($M(f) \ge 0$ whenever $f \ge 0$), normalized ($M(1) = 1$), extends the pullback ($M(h \circ \mathrm{pr}_S) = h$ for all $h \in L^\infty(S)$), is $G$-equivariant ($M(g \cdot f) = g \cdot M(f)$, where $(g \cdot f)(h', s) = f(g^{-1}h', g^{-1}s)$ and $(g \cdot u)(s) = u(g^{-1}s)$), and satisfies the conditional expectation property $M((h \circ \mathrm{pr}_S) \cdot f) = h \cdot M(f)$ for all $h \in L^\infty(S)$ and $f \in L^\infty(G \times S)$.

## Sources

- Robert J. Zimmer, *Amenable ergodic group actions and an application to Poisson boundaries of random walks*, J. Funct. Anal. 27 (1978), 350–372, [DOI 10.1016/0022-1236(78)90013-7](https://doi.org/10.1016/0022-1236(78)90013-7).
- Marc Burger and Nicolas Monod, *Continuous bounded cohomology and applications to rigidity theory*, Geom. Funct. Anal. 12 (2002), 219–280, [DOI 10.1007/s00039-002-8245-9](https://doi.org/10.1007/s00039-002-8245-9); [author PDF](https://www.epfl.ch/labs/egg/wp-content/uploads/2020/06/gafa.pdf), Section 2.2, Definition 2.2.1, Theorem 2.2.2, and Remarks 2.2.3(i), pp. 246–247.
- Nicolas Monod, *On the bounded cohomology of semi-simple groups, S-arithmetic groups and products*, J. Reine Angew. Math. 640 (2010), 167–202, [DOI 10.1515/CRELLE.2010.024](https://doi.org/10.1515/CRELLE.2010.024); [arXiv:0710.5361v1](https://arxiv.org/abs/0710.5361v1), Section 3.A.
