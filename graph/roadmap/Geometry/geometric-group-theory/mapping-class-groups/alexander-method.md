# The Alexander method for mapping classes

If an orientation-preserving homeomorphism $\phi$ of a surface $S$ preserves the isotopy classes of a filling collection of curves and arcs in minimal position with no three pairwise intersecting, then $\phi$ is isotopic to a homeomorphism preserving their union graph, has finite order in $\mathrm{Mod}(S)$, and is trivial if it fixes every vertex and oriented edge.

**Theorem (Alexander Method — Farb–Margalit, Proposition 2.8).** Let $S$ be a compact connected orientable surface (possibly with punctures and boundary), let $\phi \in \operatorname{Homeo}^+(S, \partial S)$, and let $\gamma_1, \dots, \gamma_n$ be a finite collection of essential simple closed curves and properly embedded essential arcs in $S$ such that:

1. $\gamma_i$ and $\gamma_j$ are in minimal position for all $i \ne j$;
2. $\gamma_i$ and $\gamma_j$ are not isotopic for $i \ne j$;
3. for any three distinct indices $i, j, k$, at least one of the three intersections $\gamma_i \cap \gamma_j$, $\gamma_i \cap \gamma_k$, $\gamma_j \cap \gamma_k$ is empty (no three curves pairwise intersect); and
4. $\phi(\gamma_i)$ is isotopic to $\gamma_i$ (preserving orientations if specified) for every $i = 1, \dots, n$.

Viewing $\Gamma = \bigcup_{i=1}^n \gamma_i$ as a finite graph embedded in $S$:

- $\phi$ is isotopic to a homeomorphism $\psi$ that **preserves** $\Gamma$ as a set (i.e., $\psi(\Gamma) = \Gamma$), inducing an automorphism $\phi_*$ of the finite graph $\Gamma$ (hence having finite order on $\Gamma$).
- If in addition $\Gamma$ **fills** $S$ (every connected component of $S \setminus \Gamma$ is an open disk or a once-punctured open disk), then $[\phi] \in \mathrm{Mod}(S)$ has finite order; and if the induced graph automorphism $\phi_*$ fixes every vertex and every edge of $\Gamma$ with its orientation, then $[\phi] = 1$ in $\mathrm{Mod}(S)$.

**Proof outline.** Inductively apply the bigon criterion (and half-bigon criterion for arcs) to isotope $\phi(\gamma_i)$ onto $\gamma_i$ one curve at a time while keeping earlier curves fixed: hypothesis (3) ensures no triangular obstructions arise when straightening intersections of $\phi(\gamma_k)$ with earlier curves. Once $\psi(\Gamma) = \Gamma$, $\psi$ permutes the finite set of vertices, oriented edges, and complementary disk regions of $\Gamma$; when every vertex and oriented edge is fixed, the Alexander trick on each complementary disk (and once-punctured disk) isotopes $\psi$ to the identity on $S$.

## Depends on

- [Mapping class group of an orientable surface](mapping-class-group-of-a-surface.md)
- [Bigon criterion for minimal position of curves](bigon-criterion-for-minimal-position.md)
- [Geometric and algebraic intersection numbers on a surface](geometric-and-algebraic-intersection-numbers.md)

## Proof depends on

- [Bigon criterion for minimal position of curves](bigon-criterion-for-minimal-position.md)
- [Mapping class group of an orientable surface](mapping-class-group-of-a-surface.md)

## Sources

- Benson Farb and Dan Margalit, *A Primer on Mapping Class Groups*, Princeton Mathematical Series 49, Princeton University Press, 2012, [publisher catalog](https://press.princeton.edu/books/hardcover/9780691147949/a-primer-on-mapping-class-groups), Chapter 2, Section 2.3, Proposition 2.8.
