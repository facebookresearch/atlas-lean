# Restriction isomorphism in bounded cohomology for higher-rank lattices

For an irreducible lattice $\Gamma$ in a connected simply connected semisimple group $G$ over local fields, the restriction map $H^n_{\mathrm{cb}}(G; \mathbb{R}) \to H^n_b(\Gamma; \mathbb{R})$ is an isomorphism in all degrees $n < 2\,\mathrm{rank}(G)$.

**Theorem (Burger–Monod, 1999; Monod, 2010).** Let $G = \prod_{\alpha \in A} \mathbf{G}_\alpha(k_\alpha)$ be a finite product of connected simply connected almost $k_\alpha$-simple $k_\alpha$-groups over local fields $k_\alpha$ with total rank $r = \sum_{\alpha \in A} \mathrm{rank}_{k_\alpha}(\mathbf{G}_\alpha)$, and let $\Gamma < G$ be an irreducible lattice. Then the restriction homomorphism

$$
H^n_{\mathrm{cb}}(G; \mathbb{R}) \longrightarrow H^n_b(\Gamma; \mathbb{R})
$$

is an isomorphism for all integers $0 \le n < 2r$.

## Depends on

- [Continuous bounded cohomology of a locally compact group](continuous-bounded-cohomology-of-locally-compact-groups.md)
- [Subgroup](../../group-basics/subgroup.md)

## Proof depends on

- [Vanishing of bounded cohomology for higher-rank simple algebraic groups](vanishing-of-bounded-cohomology-for-higher-rank-simple-groups.md)
- [Vanishing of continuous bounded cohomology for products of locally compact groups](vanishing-of-continuous-bounded-cohomology-for-products.md)

## Expansion

Split out: (1) Eckmann–Shapiro induction identifying $H^n_b(\Gamma; \mathbb{R})$ with $H^n_{\mathrm{cb}}(G; L^\infty(G/\Gamma))$ (Monod 2001); (2) splitting $L^\infty(G/\Gamma) = \mathbb{R} \oplus L^\infty_0(G/\Gamma)$ via integration against the normalized $G$-invariant probability measure on $G/\Gamma$; (3) semi-separability of $L^\infty_0(G/\Gamma)$ and absence of factor-invariant vectors by irreducibility of $\Gamma$ (Monod Crelle Lemma 4.3); and (4) vanishing of $H^n_{\mathrm{cb}}(G; L^\infty_0(G/\Gamma))$ for $n < 2\,\mathrm{rank}(G)$ (Monod Crelle Theorem 1.2 and Corollary 1.4).

## Sources

- Nicolas Monod, *On the bounded cohomology of semi-simple groups, S-arithmetic groups and products*, J. Reine Angew. Math. 640 (2010), 167–202, [DOI 10.1515/CRELLE.2010.024](https://doi.org/10.1515/CRELLE.2010.024); [arXiv:0710.5361v1](https://arxiv.org/abs/0710.5361v1), Theorem 1.2 and Corollary 1.4.
- Marc Burger and Nicolas Monod, *Bounded cohomology of lattices in higher rank Lie groups*, J. Eur. Math. Soc. 1 (1999), 199–235, [DOI 10.1007/s100970050007](https://doi.org/10.1007/s100970050007).
