# Yau's conjecture, generic density, and Song's theorem on infinitely many minimal hypersurfaces

In every closed smooth manifold of dimension $3 \le n + 1 \le 7$, minimal hypersurfaces are dense and admit equidistributed sequences for generic Riemannian metrics, and by Song's theorem every smooth Riemannian metric without exception admits infinitely many distinct smooth closed embedded minimal hypersurfaces.

Let $M^{n+1}$ be a closed smooth manifold without boundary of dimension $3 \le n + 1 \le 7$.

1. (**Generic density and equidistribution.**) There exists a dense $G_\delta$ subset $\mathcal{G}$ of the space of smooth Riemannian metrics on $M^{n+1}$ (in the $C^\infty$ topology) such that for every $g \in \mathcal{G}$:
   - (**Irie–Marques–Neves 2018.**) The union of all smooth, closed, connected, embedded minimal hypersurfaces in $(M^{n+1}, g)$ is dense in $M^{n+1}$.
   - (**Marques–Neves–Song 2019.**) There exists a sequence $\{\Sigma_k\}_{k \ge 1}$ of smooth, closed, connected, embedded minimal hypersurfaces in $(M^{n+1}, g)$ that is equidistributed in $M^{n+1}$, meaning that for every $f \in C^\infty(M)$,

$$\lim_{k \to \infty} \frac{1}{\sum_{j=1}^k \operatorname{Area}_g(\Sigma_j)} \sum_{j=1}^k \int_{\Sigma_j} f\,dA_g = \frac{1}{\operatorname{Vol}(M, g)} \int_M f\,dV_g.$$

2. (**Resolution of Yau's conjecture: Song's theorem (2023).**) For *every* smooth Riemannian metric $g$ on $M^{n+1}$ ($3 \le n + 1 \le 7$, with no genericity or curvature assumption), $(M^{n+1}, g)$ contains infinitely many distinct smooth, closed, connected, embedded minimal hypersurfaces.

## Depends on

- [Almgren–Pitts min-max theory and the volume spectrum](almgren-pitts-min-max-theory.md)
- [Liokumovich–Marques–Neves Weyl law for the volume spectrum](liokumovich-marques-neves-weyl-law.md)

## Proof depends on


- [Almgren–Pitts min-max theory and the volume spectrum](almgren-pitts-min-max-theory.md)
- [Liokumovich–Marques–Neves Weyl law for the volume spectrum](liokumovich-marques-neves-weyl-law.md)
- [Cylindrical completion of a compact Riemannian manifold](cylindrical-completion.md)
- [Relative p-width of a compact manifold with boundary](compact-relative-p-width.md)
- [Monotonicity of compact relative widths under inclusion](compact-relative-width-monotonicity.md)
- [The p-width of a complete noncompact manifold](exhaustion-p-width.md)

## Expansion

1. **Generic density.** Separate White's bumpy metrics theorem, countability of the positive integer sums of areas of disjoint embedded minimal hypersurfaces at a bumpy metric, width realization, and continuity of each fixed width in the uniform metric topology (Irie–Marques–Neves, Lemma 2.1). For a metric whose minimal hypersurfaces avoid a nonempty open ball $U$, use a conformal deformation supported in $U$ that increases the total volume. If every minimal hypersurface avoids $U$ for every metric on the deformation path, each width takes values in the same countable set. By continuity it is constant on the path, contrary to the Weyl law for the increased volume. The perturbation argument, the local nondegeneracy and persistence steps, and the Baire-category conclusion remain to be decomposed.

2. **Generic equidistribution.** Separate the almost-everywhere differentiability and width derivative formula after perturbing a finite-dimensional metric family (Marques–Neves–Song, Lemma 2), and the convex-hull lemma for limiting gradients of nearly constant Lipschitz functions (Lemma 3). The local deformations used in the proof are general symmetric tensor variations, not just conformal changes. The construction of those deformations, the use of the Weyl law and the convex-hull lemma to obtain area-weighted combinations, and the passage from those combinations to an equidistributed sequence on a residual set of metrics remain to be decomposed.

3. **Song's theorem for arbitrary metrics.** The linked pages specify the cylindrical completion, the compact relative width, its monotonicity under inclusion, and the exhaustion definition. Inclusion monotonicity makes the sequence of widths nondecreasing; cofinality of compact exhaustions gives independence of the exhaustion. Under the finiteness assumption, the construction of the compact core by repeated cutting along minimal hypersurfaces locally area-minimizing on at least one side remains to be decomposed, including the treatment of one-sided and degenerate hypersurfaces. So do the cylindrical width estimates: if $A$ is the largest cross-sectional area, Song proves $\omega_{p+1}-\omega_p\ge A$ and $\omega_p=pA+O(p^{1/(n+1)})$, not convergence of the consecutive gaps. The remaining min-max argument realizes the widths by closed hypersurfaces confined to the core interior, not by hypersurfaces escaping along the ends. The intersection property and area comparison in the core and the final counting contradiction under the finiteness assumption also remain to be decomposed.

## Sources

- K. Irie, F. C. Marques, and A. Neves, [*Density of minimal hypersurfaces for generic metrics*](https://doi.org/10.4007/annals.2018.187.3.8), Ann. of Math. (2) 187 (2018), 963–972, Theorem 1.1.
- F. C. Marques, A. Neves, and A. Song, [*Equidistribution of minimal hypersurfaces for generic metrics*](https://doi.org/10.1007/s00222-018-00850-5), Invent. Math. 216 (2019), 421–443, Theorem 1.
- A. Song, [*Existence of infinitely many minimal hypersurfaces in closed manifolds*](https://doi.org/10.4007/annals.2023.197.3.1), Ann. of Math. (2) 197 (2023), 859–895, Theorem 1.
