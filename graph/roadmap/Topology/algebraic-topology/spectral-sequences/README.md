# Spectral sequences in topology

The Serre spectral sequence relates the homology or cohomology of a fibration to its base and fibres. The Atiyah–Hirzebruch spectral sequence computes a generalized theory from the skeleta of a space. Their common algebraic tools are collected under [spectral sequences in homological algebra](../../../CategoryTheory/homological-algebra/spectral-sequences/README.md).

## Concepts

- [Lifting a disk homotopy with prescribed boundary values](relative-disk-lifting.md) allows control of the boundary in a path pullback.
- [Homotopy invariance of singular cohomology](cohomology-homotopy-invariance.md) compares the restrictions at the ends of a constant side of a homotopy square.
- [Fibre monodromy and local coefficients](local-coefficient-monodromy.md) describe what a loop in the base does to the homology of a fibre.
- [Homological Leray–Serre spectral sequence](homological-serre-spectral-sequence.md) computes homology of a total space from its base and fibres.
- [The first page of the Serre filtration over characteristic disks](serre-first-page-over-characteristic-disks.md) splits the first page into one copy of the fibre homology per cell.
- [The first differential of the Serre spectral sequence is the cellular boundary](serre-first-differential-is-cellular-boundary.md) identifies the first differential with the cellular boundary.
- [Cohomological Serre spectral sequence](cohomological-serre-spectral-sequence.md) gives the cohomological version, including its edge maps.
- [Filtered cup products on the cohomological Serre pages](filtered-cup-products-on-the-cohomological-serre-pages.md)
- [The fibre-to-base interchange sign on the Serre second page](the-fibre-to-base-interchange-sign-on-the-serre-second-page.md)
- [The total-degree Leibniz rule for Serre differentials](serre-differentials-as-derivations.md)
- [The Serre filtration and the associated graded cup product](serre-filtration-and-the-associated-graded-cup-product.md)
- [Worked example: the Hopf fibration](worked-hopf-fibration.md) determines a transgression from a four-entry integral page.
- [Generalized homology and cohomology of a skeletal cofiber](skeletal-cofiber-groups.md): the contribution of each cell to the first page.
- [Cellular cochains compute singular cohomology](cellular-cochain-comparison.md): the comparison for a row of cellular cochains.
- [Abutment filtrations for a finite CW filtration](finite-filtration-abutments.md): the subquotients computed by the limiting page.
- [Atiyah–Hirzebruch spectral sequence](atiyah-hirzebruch-spectral-sequence.md) uses the skeleta of a space to compute a generalized theory.

The [Leibniz rule](serre-differentials-as-derivations.md) lets one compute a differential on products from its values on generators. In the [Hopf fibration](worked-hopf-fibration.md), the transgression goes from the fibre edge to the base edge. More generally, let $R$ be a commutative ring. For an $R$-oriented spherical fibration with fibre an $R$-homology $(n-1)$-sphere, $n\ge 2$, the differential $d_n$ on the orientation class in bidegree $(0,n-1)$ gives the Euler class in bidegree $(n,0)$ (Miller, §29, p. 102).

The [limiting multiplication](serre-filtration-and-the-associated-graded-cup-product.md) describes products only modulo the next filtration step. Finding the possible higher-filtration terms in products of lifts is the multiplicative extension problem.

## Sources

- John McCleary, [*A User’s Guide to Spectral Sequences*](https://doi.org/10.1017/CBO9780511626289), second edition, for constructions and topological examples (not read; unverified).
- Haynes Miller, [*Algebraic Topology II*, Chapter 4](https://ocw.mit.edu/courses/18-906-algebraic-topology-ii-spring-2020/9c132d351322990b96fa38d1e2701edf_MIT18_906S20_ch4.pdf), MIT 18.906, Spring 2020, §29, Theorem 29.2 and the Euler class, pp. 101–102.
- Allen Hatcher, [*Spectral Sequences in Algebraic Topology*](https://web.archive.org/web/20241207185242id_/https://pi.math.cornell.edu/~hatcher/SSAT/SSch1.pdf), copy archived 7 December 2024, §1.2, Theorem 1.14 and the geometric description of multiplication, parts (b) and (c), pp. 24–27.
- John McCleary, [*A User’s Guide to Spectral Sequences*](https://doi.org/10.1017/CBO9780511626289.008), second edition, “The Leray–Serre spectral sequence II” (not read; unverified).
