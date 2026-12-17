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
- [Banach G-module and coefficient module](banach-g-module-and-coefficient-module.md)

## Expansion

- Prove that for a lattice $\Gamma<G$ the induction isomorphism identifies $H^n_b(\Gamma;\mathbb R)$ with $H^n_{\mathrm{cb}}(G;L^\infty(G/\Gamma))$ for every $n$, the $L^\infty$-induced module of the trivial module $\mathbb R$ being $L^\infty(G/\Gamma)$ with the right translation action (used without proof in Monod, 2007, arXiv:0710.5361v1, §4.C, equation (4.iv), p. 18, citing N. Monod, “Continuous bounded cohomology of locally compact groups”, 2001, 10.1.3).
- Prove that $L^\infty(G/\Gamma)=\mathbb R\oplus L^\infty_0(G/\Gamma)$, where $L^\infty_0(G/\Gamma)$ is the subspace of functions of integral zero for the normalized $G$-invariant measure on $G/\Gamma$, which identifies with the quotient $L^\infty(G/\Gamma)/\mathbb R$, and that $L^\infty_0(G/\Gamma)$ is a [semi-separable coefficient $G$-module](banach-g-module-and-coefficient-module.md) (stated without proof in Monod, 2007, arXiv:0710.5361v1, §4.C, proof of Corollary 1.4, p. 19).
- Prove that if $H^n_{\mathrm{cb}}(G;L^\infty_0(G/\Gamma))=0$ for all $n<2\,\mathrm{rank}(G)$, then the restriction map $H^n_{\mathrm{cb}}(G;\mathbb R)\to H^n_b(\Gamma;\mathbb R)$ is an isomorphism for all $n<2\,\mathrm{rank}(G)$ (used without proof in Monod, 2007, arXiv:0710.5361v1, §4.C, proof of Corollary 1.4, p. 19, citing N. Monod, “Continuous bounded cohomology of locally compact groups”, 2001, Corollary 10.1.7).
- Prove that $\Gamma$ is irreducible if and only if $\Gamma\cdot N$ is dense in $G$ for every closed normal subgroup $N$ of $G$ that is the product of the compact factors with at least one isotropic almost simple factor (used without proof in Monod, 2007, arXiv:0710.5361v1, §4.C, Remark 4.7, p. 19, citing G. A. Margulis, “Discrete subgroups of semisimple Lie groups”, 1991, II.6.7).
- Prove that if $\Gamma\cdot N$ is dense in $G$ for every such $N$, then $L^\infty_0(G/\Gamma)$ has no nonzero vector fixed by any such $N$ (stated without proof in Monod, 2007, arXiv:0710.5361v1, §4.C, proof of Corollary 1.4, p. 19).
- Prove that every semi-separable coefficient $G$-module $V$ with $V^N=0$ for every such $N$ has $H^n_{\mathrm{cb}}(G;V)=0$ for all $n<2\,\mathrm{rank}(G)$ (Monod, 2007, arXiv:0710.5361v1, §1, Theorem 1.2(i), p. 2, proved in §4.A, pp. 16–17, with Remark 4.1, p. 16, and Remark 4.7, p. 19).

## Sources

- Nicolas Monod, *On the bounded cohomology of semi-simple groups, S-arithmetic groups and products*, J. Reine Angew. Math. 640 (2010), 167–202, [DOI 10.1515/CRELLE.2010.024](https://doi.org/10.1515/CRELLE.2010.024); [arXiv:0710.5361v1](https://arxiv.org/abs/0710.5361v1), Theorem 1.2 and Corollary 1.4.
- Marc Burger and Nicolas Monod, *Bounded cohomology of lattices in higher rank Lie groups*, J. Eur. Math. Soc. 1 (1999), 199–235, [DOI 10.1007/s100970050007](https://doi.org/10.1007/s100970050007).
- arXiv:0710.5361v1 (2007), read; published as N. Monod, *On the bounded cohomology of semi-simple groups, S-arithmetic groups and products*, J. Reine Angew. Math. 640 (2010), 167–202.
