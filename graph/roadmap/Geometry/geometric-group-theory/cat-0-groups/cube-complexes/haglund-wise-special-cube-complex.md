# Haglund–Wise special cube complexes

A locally $\mathrm{CAT}(0)$ cube complex $X$ is special (what Haglund and Wise call A-special) if its immersed hyperplanes avoid four combinatorial pathologies: no self-intersection, no one-sided hyperplanes, no direct self-osculation, and no inter-osculation.

Let $X$ be a locally $\mathrm{CAT}(0)$ cube complex. An **immersed hyperplane** in $X$ is a connected component of glued midcubes (equivalently the image of a hyperplane of $\widetilde{X}$ under the universal covering map). Two distinct edges dual to hyperplanes **osculate** at a vertex $v$ if they meet at $v$ without spanning the corner of a $2$-cube at $v$.

**Definition (Haglund–Wise, Definition 3.2, A-special).** We use **special** for what Haglund and Wise call **A-special**; their separately named condition *special* does not require two-sidedness, so it admits more complexes. A locally $\mathrm{CAT}(0)$ cube complex $X$ is **special** if its immersed hyperplanes satisfy all four conditions:

1. **No self-intersection:** no immersed hyperplane crosses itself (every cube of $X$ contains at most one midcube from any given hyperplane).
2. **No one-sided hyperplanes:** every immersed hyperplane is two-sided (its dual edges admit a globally consistent transverse orientation).
3. **No direct self-osculation:** no two consistently oriented dual edges of the same hyperplane meet at a vertex without spanning a $2$-cube (equivalently, no hyperplane osculates with itself on the same side).
4. **No inter-osculation:** whenever two distinct hyperplanes $H_1$ and $H_2$ cross somewhere in $X$, they do not also osculate at any vertex of $X$.

At the level of groups we use a compact convention: a group $\Gamma$ is **special** if $\Gamma \cong \pi_1(X)$ for a compact special (A-special) cube complex $X$, and **virtually special** if $\Gamma$ has a finite-index special subgroup. (For compact $X$, the four conditions are motivated by the companion local-isometry embedding theorem into the Salvetti complex $S_\Lambda$ of the right-angled Artin group of a finite graph $\Lambda$.)

## Depends on

- [Metric cube complexes and Gromov's link condition](metric-cube-complex-and-gromov-link-condition.md)
- [Hyperplanes and halfspaces in CAT(0) cube complexes](hyperplanes-and-halfspaces-in-cat0-cube-complexes.md)
- [Right-angled Artin groups and the Salvetti complex](right-angled-artin-group-and-salvetti-complex.md)

## Proof depends on

None.

## Sources

- Frédéric Haglund and Daniel T. Wise, *Special cube complexes*, Geometric and Functional Analysis 17 (2008), 1551–1620, [DOI 10.1007/s00039-007-0629-4](https://doi.org/10.1007/s00039-007-0629-4), Section 3, Definition 3.2.
- Daniel T. Wise, *The Structure of Groups with a Quasiconvex Hierarchy*, Annals of Mathematics Studies 209, Princeton University Press, 2021, [publisher catalog](https://press.princeton.edu/books/paperback/9780691170442/the-structure-of-groups-with-a-quasiconvex-hierarchy), Chapter 4.
