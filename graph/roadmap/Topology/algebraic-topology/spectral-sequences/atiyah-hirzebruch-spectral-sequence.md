# Atiyah–Hirzebruch spectral sequence

Let $T$ be a spectrum representing a generalized theory and $X$ a finite CW complex. Filter $X$ by its skeleta and apply the long exact sequences in the theory. The pointed cofibers $X^s_+/X^{s-1}_+$ are wedges of spheres, one $S^s$ for each $s$-cell. Here $X^{-1}=\varnothing$ and $+$ adjoins a disjoint basepoint, so the formula includes degree zero. Suspension identifies the contribution of a cell with a coefficient group of the theory. The first differential is the ordinary cellular differential with those coefficients.

The resulting second pages, with constant coefficients given by the theory at a point, are

$$
E_2^{s,t}=H^s(X;T^t(\mathrm{pt}))\quad\Longrightarrow\quad T^{s+t}(X),
\qquad
E^2_{s,t}=H_s(X;T_t(\mathrm{pt}))\quad\Longrightarrow\quad T_{s+t}(X).
$$

The finite skeletal filtration gives the associated graded of the abutment, even if the coefficient groups are nonzero in arbitrarily many degrees. For ordinary integral cohomology the coefficient group is concentrated in degree zero, so only one row is present and no higher differential can occur. A generalized theory can have several nonzero rows, and collapse still leaves open the possibility of extensions.

Serre and Atiyah–Hirzebruch both use a skeletal filtration. In the Atiyah–Hirzebruch sequence the coefficients are supplied by a generalized theory of a point. In the Serre sequence they are the homology or cohomology of the fibres, with the base’s possible monodromy action.

## Depends on

- [Generalized homology represented by a spectrum](../stable-homotopy-theory/generalized-homology.md)
- [Convergence and extensions](../../../CategoryTheory/homological-algebra/spectral-sequences/convergence-and-extensions.md): a finite skeletal filtration identifies the graded pieces and isolates the extension problem.
- [Spectra](../stable-homotopy-theory/spectra.md): a representing spectrum supplies the coefficient groups in all degrees.
- [Spectral sequence pages and indexing](../../../CategoryTheory/homological-algebra/spectral-sequences/pages-and-indexing.md): the filtration and complementary degree index the two page complexes.
- [Cohomology represented by a spectrum](../stable-homotopy-theory/spectrum-cohomology.md): the represented theory supplies the cohomological abutment and the coefficient groups of the second page.
- [CW complexes](../homotopy-theory/cw-complex.md): the skeleta give a finite filtration by cellular stages.
- [Singular homology with coefficients](../homology-cohomology/singular-homology-functor.md): ordinary homology gives the homological second page.
- [Singular cohomology](../homology-cohomology/singular-cohomology-coefficients.md): ordinary cohomology gives the cohomological second page.
- [Cellular chain complex](../homology-cohomology/cellular-chain-complex.md)
- [Quotients by based subcomplexes](../../not-yet-classified/based-cwcomplex/quotient.md)
- [Wedges of based CW complexes](../../not-yet-classified/based-cwcomplex/wedge.md)

## Proof depends on

- [Exact couples](../../../CategoryTheory/homological-algebra/spectral-sequences/exact-couples.md): the long exact sequences of skeletal pairs produce the pages and connecting homomorphisms.
- [Quotients of consecutive skeleta](../homology-cohomology/singular-homology/cw-skeleta-quotient-wedge-of-spheres.md): the wedge description in positive dimensions for nonempty $X$.
- [Generalized homology and cohomology of a skeletal cofiber](skeletal-cofiber-groups.md): the first page has one coefficient group per cell, including the vertices.
- [Cellular chains compute singular homology](../homology-cohomology/cellular-homology.md): the ordinary cellular differential identifies the homological second page.
- [Cellular cochains compute singular cohomology](cellular-cochain-comparison.md): use the constant group $T^t(\mathrm{pt})$ in row $t$.
- [Abutment filtrations for a finite CW filtration](finite-filtration-abutments.md): apply the image and restriction-kernel formulas to $X^s$.

## Expansion

Identify the first differentials in the sphere coordinates. Show that the
connecting maps act by the integral cellular boundary matrix on the sums
with coefficients $T_t(\mathrm{pt})$ and by its transpose on the products
with coefficients $T^t(\mathrm{pt})$. Match the suspension and orientation
conventions, including the endpoint signs for a one-cell.

## Sources

- Douglas C. Ravenel, [*Nilpotence and Periodicity in Stable Homotopy Theory*](https://www.sas.rochester.edu/mth/sites/doug-ravenel/mybooks/nilpb2026.pdf), Princeton University Press, 1992, author's online edition, Appendix A, (A.3.6) and Theorem A.3.7(a)–(b), pp. 135–136, for the skeletal construction in homology and both second pages.
- Allen Hatcher, [*Spectral Sequences in Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/SSAT/SSch1.pdf), §1.1, “General Homology Theories,” for the Atiyah–Hirzebruch special case and its cohomology analogue.
- John McCleary, [*A User’s Guide to Spectral Sequences*](https://doi.org/10.1017/CBO9780511626289.014), second edition, “More Spectral Sequences in Topology.”
