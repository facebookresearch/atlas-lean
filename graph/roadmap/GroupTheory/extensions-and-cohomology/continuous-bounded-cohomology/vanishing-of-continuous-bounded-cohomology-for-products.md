# Vanishing of continuous bounded cohomology for products of locally compact groups

For a product $G = G_1 \times \cdots \times G_\ell$ of lcsc groups and a semi-separable coefficient $G$-module $V$ with $V^{G_i} = 0$ for every factor $G_i$, the continuous bounded cohomology vanishes below degree $2\ell$: $H^n_{\mathrm{cb}}(G; V) = 0$ for all $n < 2\ell$.

**Theorem (Monod, 2010; degree 2: Burger–Monod, 2002).** Let $G = G_1 \times \cdots \times G_\ell$ be a direct product of $\ell \ge 1$ locally compact second countable groups, and let $V$ be a semi-separable coefficient $G$-module. If $V$ contains no nonzero vectors invariant under any factor $G_i$ (that is, $V^{G_i} = 0$ for all $1 \le i \le \ell$), then

$$
H^n_{\mathrm{cb}}(G; V) = 0 \qquad \text{for all } 0 \le n < 2\ell.
$$

## Depends on

- [Banach G-module and coefficient module](banach-g-module-and-coefficient-module.md)
- [Continuous bounded cohomology of a locally compact group](continuous-bounded-cohomology-of-locally-compact-groups.md)

## Proof depends on

- [Burger-Monod computation of continuous bounded cohomology via amenable spaces](burger-monod-amenable-space-resolution-theorem.md)
- [The Poisson-Furstenberg boundary is a G-boundary](poisson-boundary-is-a-strong-boundary.md)

## Expansion

Split out: (1) product boundary construction $B = B_1 \times \cdots \times B_\ell$ from strong $G_i$-boundaries $B_i$ (Bader–Furman Remarks 2.4(4)); (2) the exactness and product-resolution machinery on $B_1 \times \cdots \times B_\ell$ (Monod 2010, Section 5, Remark 5.9 and Section 5.C); (3) double ergodicity and vanishing of factor-invariant bounded maps into semi-separable coefficient modules without $G_i$-invariant vectors (Monod 2010, Section 3.C and Section 5.C); and (4) induction over the $\ell$ factors establishing $H^n_{\mathrm{cb}}(G; V) = 0$ for $n < 2\ell$ (Monod 2010, Theorem 1.9).

## Sources

- Nicolas Monod, *On the bounded cohomology of semi-simple groups, S-arithmetic groups and products*, J. Reine Angew. Math. 640 (2010), 167–202, [DOI 10.1515/CRELLE.2010.024](https://doi.org/10.1515/CRELLE.2010.024); [arXiv:0710.5361v1](https://arxiv.org/abs/0710.5361v1), Theorem 1.9 and Section 5 (Remark 5.9 and Section 5.C).
- Marc Burger and Nicolas Monod, *Continuous bounded cohomology and applications to rigidity theory*, Geom. Funct. Anal. 12 (2002), 219–280, [DOI 10.1007/s00039-002-8245-9](https://doi.org/10.1007/s00039-002-8245-9); [author PDF](https://www.epfl.ch/labs/egg/wp-content/uploads/2020/06/gafa.pdf), Theorem 14 (degree 2), p. 224.
