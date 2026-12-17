# Vanishing of bounded cohomology for higher-rank simple algebraic groups

For a connected simply connected almost $k$-simple algebraic group $\mathbf{G}$ over a local field $k$, $H^n_{\mathrm{cb}}(\mathbf{G}(k); V) = 0$ for all $n < 2\,\mathrm{rank}_k(\mathbf{G})$ and every semi-separable coefficient module $V$ without invariant vectors.

**Theorem (Monod, 2010; degree 2: Burger–Monod, 1999, 2002).** Let $k$ be a local field (a non-discrete locally compact field, Archimedean or non-Archimedean), let $\mathbf{G}$ be a connected simply connected almost $k$-simple $k$-group of $k$-rank $r = \mathrm{rank}_k(\mathbf{G}) \ge 1$, and let $V$ be a continuous unitary $\mathbf{G}(k)$-representation without nonzero invariant vectors (more generally, any semi-separable coefficient $\mathbf{G}(k)$-module with $V^{\mathbf{G}(k)} = 0$). Then

$$
H^n_{\mathrm{cb}}(\mathbf{G}(k); V) = 0 \qquad \text{for all } 0 \le n < 2\,\mathrm{rank}_k(\mathbf{G}).
$$

## Depends on


- [Banach G-module and coefficient module](banach-g-module-and-coefficient-module.md)
- [Continuous bounded cohomology of a locally compact group](continuous-bounded-cohomology-of-locally-compact-groups.md)
- [Semi-separable coefficient module](semi-separable-coefficient-module.md)

## Proof depends on


- [Burger-Monod computation of continuous bounded cohomology via amenable spaces](burger-monod-amenable-space-resolution-theorem.md)
- [Furstenberg boundary G/P of a semisimple Lie group is a G-boundary](parabolic-quotient-is-a-strong-boundary.md)
- [Topology and sufficient orientation of the spherical Tits building](topologized-spherical-tits-building.md)
- [Closed range of the final measurable building coboundary](closed-range-of-building-coboundary.md)
- [Finite exact-sequence criterion for bounded-cohomology vanishing](exact-sequence-vanishing-criterion.md)

## Expansion

1. The topology and sufficient orientation of the spherical Tits building are specified. The continuous Solomon–Tits calculation remains: prove exactness in augmented degrees below the top degree $r-1$ using the relative cohomology sequence, excision, and the intermediate Bruhat filtration steps (Section 2.B, Theorem 2.7, Lemmas 2.4–2.5, and Proposition 2.9).
2. The final measurable coboundary has closed range. The remaining part of Theorem 3.9 is to transfer augmented exactness from continuous cochains to the weak-star measurable, essentially bounded cochains using continuous vectors (Proposition 3.5 and Corollary 3.7). Closed range of the final map does not assert surjectivity onto the top cochain space.
3. Semi-separability is defined. The fixed-vector implication for the split tori associated with parabolics (Proposition 3.15) and its use for maximal-parabolic quotients remain to be isolated, with any Howe–Moore ergodicity input justified separately from the Mautner fixed-vector argument.
4. Proposition 3.2 supplies the finite exact-sequence criterion. The degree-doubling step remains: build the sequence from the two opposite copies under the diagonal action and verify the required cohomology vanishings through total degree $2r-1$ (Section 1.F and Section 4.A, proof of Theorem 1.2(i), which implies Theorem 1.1).

## Sources

- Nicolas Monod, *On the bounded cohomology of semi-simple groups, S-arithmetic groups and products*, J. Reine Angew. Math. 640 (2010), 167–202, [DOI 10.1515/CRELLE.2010.024](https://doi.org/10.1515/CRELLE.2010.024); [arXiv:0710.5361v1](https://arxiv.org/abs/0710.5361v1), Theorem 1.1 and Sections 2–3.
- Marc Burger and Nicolas Monod, *Bounded cohomology of lattices in higher rank Lie groups*, J. Eur. Math. Soc. 1 (1999), 199–235, [DOI 10.1007/s100970050007](https://doi.org/10.1007/s100970050007).
