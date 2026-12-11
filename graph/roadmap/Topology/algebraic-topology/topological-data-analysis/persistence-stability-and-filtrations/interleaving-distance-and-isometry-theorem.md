# Isometry theorem for interleaving and bottleneck distances

For pointwise finite-dimensional (and more generally q-tame) $\mathbb{R}$-persistence modules over a field, the interleaving distance equals the bottleneck distance between their barcodes, combining algebraic stability and converse stability into an isometry.

Let $U, V \colon (\mathbb{R}, \le) \to \mathrm{Vect}_k$ be pointwise finite-dimensional persistence modules over a field $k$, with unique interval barcodes $\mathcal{B}(U)$ and $\mathcal{B}(V)$ given by [Crawley-Boevey's decomposition theorem](../persistence-modules-and-barcodes/exists-iso-sigma-interval-module.md) and [barcode uniqueness](../persistence-modules-and-barcodes/interval-module-decomposition-unique.md). Let $d_I(U, V) = \inf\{\delta \ge 0 : U \text{ and } V \text{ are } \delta\text{-interleaved}\} \in [0, +\infty]$ be the interleaving extended pseudometric defined from [$\delta$-interleaving](../persistence-modules-and-barcodes/interleaving.md), and let $d_B(\mathcal{B}(U), \mathcal{B}(V))$ be the [bottleneck distance](../persistence-modules-and-barcodes/bottleneck-dist.md) (extended to arbitrary interval multisets via $\delta$-matchings). Combining the [algebraic stability theorem](../persistence-modules-and-barcodes/is-matching-of-interleaving.md) ($d_B \le d_I$) and [converse stability for decomposable modules](../persistence-modules-and-barcodes/interleaving-of-is-matching.md) ($d_I \le d_B$) yields the isometry

$$d_I(U, V) = d_B\bigl(\mathcal{B}(U), \mathcal{B}(V)\bigr).$$

The same equality holds for q-tame $\mathbb{R}$-persistence modules (Chazal–de Silva–Glisse–Oudot 2016, Theorem 5.14).

## Depends on

- [Crawley-Boevey's decomposition theorem](../persistence-modules-and-barcodes/exists-iso-sigma-interval-module.md)
- [The barcode is unique (Krull–Remak–Schmidt–Azumaya)](../persistence-modules-and-barcodes/interval-module-decomposition-unique.md)
- [$\delta$-interleaving](../persistence-modules-and-barcodes/interleaving.md)
- [Bottleneck distance between barcodes](../persistence-modules-and-barcodes/bottleneck-dist.md)

## Proof depends on

- [Triangle inequality for interleavings](../persistence-modules-and-barcodes/interleaving-trans.md)
- [Algebraic stability theorem](../persistence-modules-and-barcodes/is-matching-of-interleaving.md)
- [Converse stability for decomposable modules](../persistence-modules-and-barcodes/interleaving-of-is-matching.md)
- [Crawley-Boevey's decomposition theorem](../persistence-modules-and-barcodes/exists-iso-sigma-interval-module.md)

## Sources

- F. Chazal, V. de Silva, M. Glisse, and S. Oudot, [*The Structure and Stability of Persistence Modules*](https://doi.org/10.1007/978-3-319-42545-0), SpringerBriefs in Mathematics, Springer, 2016, Chapter 5, Theorem 5.14 (Isometry Theorem, pp. 86–88).
- F. Chazal, V. de Silva, and S. Oudot, [Persistence stability for geometric complexes](https://doi.org/10.1007/s10711-013-9937-z), *Geometriae Dedicata* 173 (2014), 193–214, Theorem 2.3 (the algebraic stability direction $d_B \le d_I$).
