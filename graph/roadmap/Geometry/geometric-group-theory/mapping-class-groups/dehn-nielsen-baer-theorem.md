# Dehn–Nielsen–Baer theorem

For every closed connected orientable surface $S_g$ of genus $g \ge 1$, the induced outer-automorphism map gives an isomorphism $\mathrm{Mod}^{\pm}(S_g) \cong \operatorname{Out}(\pi_1(S_g))$, identifying $\mathrm{Mod}(S_g)$ with the index-$2$ subgroup $\operatorname{Out}^+(\pi_1(S_g))$ acting trivially on $H_2(\pi_1(S_g); \mathbb{Z}) \cong \mathbb{Z}$.

**Theorem (Dehn–Nielsen–Baer — Farb–Margalit, Theorem 8.1).** Let $S_g$ be a closed connected orientable surface of genus $g \ge 1$. Then the natural homomorphism

$$
\sigma : \mathrm{Mod}^{\pm}(S_g) \xrightarrow{\;\sim\;} \operatorname{Out}\bigl(\pi_1(S_g)\bigr)
$$

is a group isomorphism. Under $\sigma$, the orientation-preserving mapping class group $\mathrm{Mod}(S_g)$ corresponds precisely to the index-$2$ subgroup $\operatorname{Out}^+(\pi_1(S_g))$ of outer automorphisms acting as $+1$ on the orientation group $H_2(\pi_1(S_g); \mathbb{Z}) \cong \mathbb{Z}$ (identified with $H_2(S_g; \mathbb{Z})$).

**Boundary caveats.** For $g = 0$, $\pi_1(S^2) = 1$ gives $\operatorname{Out}(1) = 1$ whereas $\mathrm{Mod}^{\pm}(S^2) \cong \mathbb{Z}/2\mathbb{Z}$. For surfaces $S_{g, n}$ with $n \ge 1$ punctures and negative Euler characteristic $\chi(S_{g, n}) < 0$ (Farb–Margalit, Theorem 8.8), $\mathrm{Mod}^{\pm}(S_{g, n})$ is isomorphic to the subgroup $\operatorname{Out}^\star(\pi_1(S_{g, n}))$ of $\operatorname{Out}(\pi_1(S_{g, n}))$ preserving the set of conjugacy classes of peripheral loops around the punctures (which equals all of $\operatorname{Out}(F_2) \cong \mathrm{GL}_2(\mathbb{Z})$ for the once-punctured torus $S_{1, 1}$, and is a proper subgroup for other punctured surfaces with $\chi < 0$).

**Proof outline.** For $g = 1$, $\operatorname{Out}(\mathbb{Z}^2) = \mathrm{GL}_2(\mathbb{Z})$ matches $\mathrm{Mod}^{\pm}(T^2)$. For $g \ge 2$, $S_g$ is a $K(\pi_1(S_g), 1)$ aspherical manifold, so every outer automorphism of $\pi_1(S_g)$ is induced by a homotopy equivalence $S_g \to S_g$, and two homotopic homeomorphisms are isotopic (Baer–Epstein), giving injectivity of $\sigma$. For surjectivity, a lift of the homotopy equivalence to the universal cover $\mathbb{H}^2$ is a quasi-isometry extending to a $\pi_1(S_g)$-equivariant homeomorphism of $\partial \mathbb{H}^2 = S^1$ that preserves linking of geodesic endpoints, allowing the homotopy equivalence to be replaced by a homeomorphism via Nielsen's boundary construction (or by mapping a filling system of simple closed curves to simple closed curves).

## Depends on

- [Mapping class group of an orientable surface](mapping-class-group-of-a-surface.md)
- [Classification of closed surfaces](../../../Topology/manifolds-geometric-topology/classification-of-surfaces/classification-of-surfaces.md)
- [Group isomorphism](../../../GroupTheory/group-basics/homomorphisms-and-isomorphism-theorems/group-isomorphism.md)

## Proof depends on

- [Mapping class group of the torus is SL_2(Z)](mapping-class-group-of-torus.md)
- [Mapping class group of an orientable surface](mapping-class-group-of-a-surface.md)

## Sources

- Jakob Nielsen, *Untersuchungen zur Topologie der geschlossenen zweiseitigen Flächen*, Acta Mathematica 50 (1927), 189–358, [DOI 10.1007/BF02421324](https://doi.org/10.1007/BF02421324).
- Reinhold Baer, *Isotopie von Kurven auf orientierbaren, geschlossenen Flächen und ihr Zusammenhang mit der topologischen Deformation der Flächen*, Journal für die reine und angewandte Mathematik 159 (1928), 101–116, [DOI 10.1515/crll.1928.159.101](https://doi.org/10.1515/crll.1928.159.101).
- Benson Farb and Dan Margalit, *A Primer on Mapping Class Groups*, Princeton Mathematical Series 49, Princeton University Press, 2012, [publisher catalog](https://press.princeton.edu/books/hardcover/9780691147949/a-primer-on-mapping-class-groups), Chapter 8, Theorems 8.1 and 8.8.
