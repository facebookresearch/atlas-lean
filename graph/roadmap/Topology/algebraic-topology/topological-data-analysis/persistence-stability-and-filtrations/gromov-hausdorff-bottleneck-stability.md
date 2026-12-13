# Gromov–Hausdorff bottleneck stability of Vietoris–Rips and Čech persistence

For any two totally bounded metric spaces $X$ and $Y$, the bottleneck distance between the persistence diagrams of their Vietoris–Rips filtrations — and likewise of their intrinsic Čech filtrations — is at most twice their Gromov–Hausdorff distance.

Let $(X, d_X)$ and $(Y, d_Y)$ be nonempty totally bounded metric spaces (in particular, finite point clouds), let $k \ge 0$ be an integer, and let $\mathbb{F}$ be a field. Let $\mathrm{VR}_r(X)$ denote the [Vietoris–Rips complex](../simplicial-complexes-from-point-clouds/rips-complex.md) at scale $r \in \mathbb{R}$ (simplices of pairwise diameter at most $r$), and let $\check{C}_r(X)$ denote the intrinsic [Čech complex](../simplicial-complexes-from-point-clouds/cech-complex.md) at radius $r$ (nerve of closed balls $\bar{B}_X(x, r)$ with common witness in $X$). Then the persistence modules $H_k(\mathrm{VR}_\bullet(X); \mathbb{F})$ and $H_k(\check{C}_\bullet(X); \mathbb{F})$ are q-tame (pointwise finite-dimensional when $X$ is finite). By Chazal–de Silva–Oudot (2014, Lemma 4.4 and Proposition 4.2), any correspondence $R \in \mathcal{C}(X, Y)$ with $\operatorname{dis}(R) < \varepsilon$ (for $\varepsilon > 2\, d_{\mathrm{GH}}(X, Y)$) induces $\varepsilon$-interleavings on both Vietoris–Rips and intrinsic Čech persistent homology modules. Taking $\varepsilon \downarrow 2\, d_{\mathrm{GH}}(X, Y)$ yields

$$d_B\bigl(\mathrm{Dgm}_k(\mathrm{VR}(X)), \mathrm{Dgm}_k(\mathrm{VR}(Y))\bigr) \le 2\, d_{\mathrm{GH}}(X, Y)$$

and

$$d_B\bigl(\mathrm{Dgm}_k(\check{C}(X)), \mathrm{Dgm}_k(\check{C}(Y))\bigr) \le 2\, d_{\mathrm{GH}}(X, Y).$$

Both inequalities are sharp with factor $2$: for two-point spaces at distances $a$ and $a + 2\delta$, $d_{\mathrm{GH}} = \delta$ while the $H_0$ bar endpoints differ by $2\delta$ in both Vietoris–Rips and intrinsic Čech persistence.

## Depends on

- [Vietoris–Rips complex](../simplicial-complexes-from-point-clouds/rips-complex.md)
- [Čech complex](../simplicial-complexes-from-point-clouds/cech-complex.md)
- [Isometry theorem for interleaving and bottleneck distances](interleaving-distance-and-isometry-theorem.md)
- [Correspondence characterization of Gromov–Hausdorff distance](gromov-hausdorff-correspondence-characterization.md)

## Proof depends on

- [The Vietoris–Rips complex is a filtration](../simplicial-complexes-from-point-clouds/rips-complex-mono.md)
- [The Čech complex is a filtration](../simplicial-complexes-from-point-clouds/cech-complex-mono.md)
- [Algebraic stability theorem](../persistence-modules-and-barcodes/is-matching-of-interleaving.md)
- [Isometry theorem for interleaving and bottleneck distances](interleaving-distance-and-isometry-theorem.md)
- [Correspondence characterization of Gromov–Hausdorff distance](gromov-hausdorff-correspondence-characterization.md)

## Sources

- F. Chazal, V. de Silva, and S. Oudot, [Persistence stability for geometric complexes](https://doi.org/10.1007/s10711-013-9937-z), *Geometriae Dedicata* 173 (2014), 193–214, Proposition 4.2, Lemma 4.4, and Theorem 5.2 (p. 207).
- F. Chazal, V. de Silva, M. Glisse, and S. Oudot, [*The Structure and Stability of Persistence Modules*](https://doi.org/10.1007/978-3-319-42545-0), SpringerBriefs in Mathematics, Springer, 2016, §5.4.
