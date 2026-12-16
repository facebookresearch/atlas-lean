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

- [Generalized homology represented by a spectrum](../stable-homotopy-theory/generalized-homology-and-cohomology-theories/generalized-homology.md)
- [Convergence and extensions](../../../CategoryTheory/homological-algebra/spectral-sequences/convergence-and-extensions.md): a finite skeletal filtration identifies the graded pieces and isolates the extension problem.
- [Spectra](../stable-homotopy-theory/spectra-and-the-stable-homotopy-category/spectra.md): a representing spectrum supplies the coefficient groups in all degrees.
- [Spectral sequence pages and indexing](../../../CategoryTheory/homological-algebra/spectral-sequences/pages-and-indexing.md): the filtration and complementary degree index the two page complexes.
- [Cohomology represented by a spectrum](../stable-homotopy-theory/generalized-homology-and-cohomology-theories/spectrum-cohomology.md): the represented theory supplies the cohomological abutment and the coefficient groups of the second page.
- [CW complexes](../homotopy-theory/cw-complex.md): the skeleta give a finite filtration by cellular stages.
- [Singular homology with coefficients](../homology-cohomology/singular-homology-theory/singular-homology-functor.md): ordinary homology gives the homological second page.
- [Singular cohomology](../homology-cohomology/singular-cohomology-and-cup-products/singular-cohomology-coefficients.md): ordinary cohomology gives the cohomological second page.
- [Cellular chain complex](../homology-cohomology/cellular-homology-of-cw-complexes/cellular-chain-complex.md)

## Proof depends on

- [Exact couples](../../../CategoryTheory/homological-algebra/spectral-sequences/exact-couples.md): the long exact sequences of skeletal pairs produce the pages and connecting homomorphisms.
- [Cellular chains compute singular homology](../homology-cohomology/cellular-homology-of-cw-complexes/cellular-homology.md): the ordinary cellular differential identifies the homological second page.

## Expansion

Separate the cofiber description of each pair of consecutive skeleta,
the suspension and wedge identifications of the generalized groups of
the cofibres, and the proof that the connecting maps give the ordinary
cellular differential with coefficients in the theory of a point.
Include the cellular cochain comparison for the cohomological second
page and the finite filtration of each abutment.

## Sources

- Allen Hatcher, [*Spectral Sequences in Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/SSAT/SSch1.pdf), §1.1, “General Homology Theories,” for the Atiyah–Hirzebruch special case and its cohomology analogue.
- John McCleary, [*A User’s Guide to Spectral Sequences*](https://doi.org/10.1017/CBO9780511626289.014), second edition, “More Spectral Sequences in Topology.”
