# Hochschild chain complex and cyclic bar model of an $A_\infty$-category

The Hochschild chain complex $CC_*(\mathcal A, \mathcal M)$ of an $A_\infty$-category is the cyclic bar complex summing over cyclically composable chains of morphisms with a differential folding all higher products $\mu^d$ around the circle; for strictly unital $\mathcal A$, Connes' operator $B$ equips $CC_*(\mathcal A)$ with a mixed complex structure.

Let $\mathcal A$ be a small $A_\infty$-category over a field $\mathbb K$ (or commutative ring $R$) and let $\mathcal M$ be an $(\mathcal A, \mathcal A)$-$A_\infty$-bimodule.

1. **Hochschild chain space:** The **Hochschild chain complex** $CC_*(\mathcal A, \mathcal M)$ is the graded direct sum over lengths $k \ge 0$,

$$
CC_*(\mathcal A, \mathcal M) = \bigoplus_{k=0}^{\infty} \bigoplus_{X_0, \dots, X_k \in \operatorname{Ob}(\mathcal A)} \mathcal M(X_k, X_0) \otimes \hom_{\mathcal A}(X_{k-1}, X_k)[1] \otimes \cdots \otimes \hom_{\mathcal A}(X_0, X_1)[1],
$$

where the cohomological degree of $m \otimes a_k \otimes \cdots \otimes a_1$ is $|m| + \sum_{j=1}^k (|a_j| - 1)$.

2. **Cyclic bar differential $b$:** The degree-$1$ differential $b : CC_*(\mathcal A, \mathcal M) \to CC_{*+1}(\mathcal A, \mathcal M)$ sums two families of terms: internal contractions applying $\mu_{\mathcal A}^j$ to consecutive factors $(a_{i+j}, \dots, a_{i+1})$ inside the word, and cyclic contractions applying $\mu_{\mathcal M}^{r|1|s}$ to the bimodule element $m$ flanked by $r$ inputs from the left end and $s$ inputs from the right end of the cyclic word, with Koszul signs from cycling the $s$ right-end elements past the remainder of the word. The $A_\infty$-bimodule relations guarantee $b^2 = 0$, and $HH_*(\mathcal A, \mathcal M) = H^*(CC_*(\mathcal A, \mathcal M), b)$ is the **Hochschild homology** of $\mathcal A$ with coefficients in $\mathcal M$.

3. **Mixed complex structure and cyclic homology:** When $\mathcal A$ is strictly unital with units $e_X$ and $\mathcal M = \mathcal A_\Delta$, the **Connes operator** $B : CC_*(\mathcal A) \to CC_{*-1}(\mathcal A)$ inserts $e_X$ at the leading slot after cycling all entries:

$$
B(a_0 \otimes a_k \otimes \cdots \otimes a_1) = \sum_{i=0}^{k} (-1)^{\eta_i} e_{X_i} \otimes a_i \otimes \cdots \otimes a_1 \otimes a_0 \otimes a_k \otimes \cdots \otimes a_{i+1},
$$

where $\eta_i = \bigl(\sum_{j=1}^{i} \|a_j\|\bigr)\bigl(|a_0| + \sum_{j=i+1}^{k} \|a_j\|\bigr)$ is the cyclic Koszul permutation sign (extending the dg cyclic bar mixed complex to $A_\infty$-categories). It satisfies $b^2 = 0$, $B^2 = 0$, and $bB + Bb = 0$ on the normalized subcomplex, defining negative cyclic homology $HC^-_*(\mathcal A) = H^*(CC_*(\mathcal A)[[u]], b + uB)$ and periodic cyclic homology $HP_*(\mathcal A) = H^*(CC_*(\mathcal A)((u)), b + uB)$ with $|u| = 2$.

## Depends on

- [$A_\infty$-modules, $A_\infty$-bimodules, and bar tensor products](../a-infinity-structures-and-homological-perturbation/a-infinity-modules-and-bimodules.md)
- [The Hochschild mixed complex of a DG algebra](../../../../../../AlgebraicGeometry/derived-algebraic-geometry/calabi-yau-structures-and-cyclic-homology-of-dg/dg-hochschild-mixed-model.md)
- [Dg category cyclic bar](../../../../../../AlgebraicGeometry/derived-algebraic-geometry/calabi-yau-structures-and-cyclic-homology-of-dg/relative-calabi-yau-foundations/dg-category-cyclic-bar.md)
- [Mixed Complex](../../../../../../CategoryTheory/homological-algebra/complexes-and-homology/hochschild-cyclic-and-mixed-complexes/mixed-complexes/mixed-complex.md)

## Proof depends on

- [$A_\infty$-modules, $A_\infty$-bimodules, and bar tensor products](../a-infinity-structures-and-homological-perturbation/a-infinity-modules-and-bimodules.md)
- [The Hochschild mixed complex of a DG algebra](../../../../../../AlgebraicGeometry/derived-algebraic-geometry/calabi-yau-structures-and-cyclic-homology-of-dg/dg-hochschild-mixed-model.md)
- [Dg category cyclic bar](../../../../../../AlgebraicGeometry/derived-algebraic-geometry/calabi-yau-structures-and-cyclic-homology-of-dg/relative-calabi-yau-foundations/dg-category-cyclic-bar.md)
- [Mixed Complex](../../../../../../CategoryTheory/homological-algebra/complexes-and-homology/hochschild-cyclic-and-mixed-complexes/mixed-complexes/mixed-complex.md)

## Sources

- E. Getzler and J. D. S. Jones, *$A_\infty$-algebras and the cyclic bar complex*, Illinois J. Math. 34 (1990), 256–283, §2–3, [doi:10.1215/ijm/1255988267](https://doi.org/10.1215/ijm/1255988267).
- M. Kontsevich and Y. Soibelman, *Notes on $A_\infty$-algebras, $A_\infty$-categories and non-commutative geometry*, Springer, 2009, §6 and §9, [doi:10.1007/978-3-540-68030-7_6](https://doi.org/10.1007/978-3-540-68030-7_6).
- S. Ganatra, *Cyclic homology, $S^1$-equivariant Floer cohomology and Calabi–Yau structures*, Geom. Topol. 27 (2023), 3461–3652, §2.2, [doi:10.2140/gt.2023.27.3461](https://doi.org/10.2140/gt.2023.27.3461).
