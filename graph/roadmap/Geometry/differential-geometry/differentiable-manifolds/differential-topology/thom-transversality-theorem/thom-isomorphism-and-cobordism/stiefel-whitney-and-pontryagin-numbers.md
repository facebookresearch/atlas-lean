# Cobordism invariance of Stiefel–Whitney and Pontryagin numbers

Every Stiefel–Whitney number of a closed smooth $n$-manifold vanishes if the manifold is an unoriented boundary, and every Pontryagin number of a closed oriented smooth $4k$-manifold vanishes if the manifold is an oriented boundary.

**Pontryagin numbers.** Let $M$ be a closed oriented smooth $4k$-manifold ($k \ge 1$). For any partition $I = (i_1, \dots, i_s)$ of $k$ ($\sum_{j=1}^s i_j = k$), the de Rham **Pontryagin number**

$$p_I[M] = \int_M p_{i_1}(TM) \wedge \cdots \wedge p_{i_s}(TM) \in \mathbb{R}$$

(which lies in $\mathbb{Z}$ because real Pontryagin classes agree via de Rham's theorem with the real images of integral Pontryagin classes in $H^{4k}(M; \mathbb{Z})$, Milnor–Stasheff Ch. 15, paired against $[M]$) vanishes whenever $M = \partial W$ is the oriented boundary of a compact oriented smooth $(4k + 1)$-manifold $W$. Hence each $p_I$ induces a well-defined group homomorphism $\Omega_{4k}^{SO} \to \mathbb{R}$ (with image in $\mathbb{Z}$).

**Stiefel–Whitney numbers.** Let $M$ be a closed smooth $n$-manifold ($n \ge 1$) with $\mathbb{F}_2$-fundamental class $[M]_2 \in H_n(M; \mathbb{F}_2)$ and Stiefel–Whitney classes $w_j(TM) \in H^j(M; \mathbb{F}_2)$ (Milnor–Stasheff Ch. 4). For any partition $I = (i_1, \dots, i_s)$ of $n$, the mod-$2$ **Stiefel–Whitney number**

$$w_I[M] = \langle w_{i_1}(TM) \smile \cdots \smile w_{i_s}(TM), [M]_2 \rangle \in \mathbb{F}_2$$

vanishes whenever $M = \partial W$ for a compact smooth $(n + 1)$-manifold $W$. Hence each $w_I$ induces a homomorphism $\Omega_n^O \to \mathbb{F}_2$.

The proof uses the bundle isomorphism $TW|_M \cong TM \oplus \underline{\mathbb{R}}$ along $M = \partial W$, Whitney sum stability of characteristic classes, and Stokes' theorem (for $p_I$) or the boundary homology relation $i_*[M]_2 = 0$ from the relative fundamental class $[W, \partial W]_2$ (for $w_I$).

## Depends on

- [Unoriented and oriented smooth cobordism rings](smooth-cobordism-rings.md)
- [Pontryagin classes via Chern–Weil theory](../../../vector-bundles/local-coordinates-of-smooth-bundle-sections/chern-weil-and-characteristic-classes/pontryagin-classes-via-chern-weil.md)
- [Singular cohomology with coefficients](../../../../../../Topology/algebraic-topology/homology-cohomology/singular-cohomology-and-cup-products/singular-cohomology-coefficients.md)
- [Cup product](../../../../../../Topology/algebraic-topology/homology-cohomology/singular-cohomology-and-cup-products/cup-product.md)
- [Fundamental class of a closed R-oriented manifold](../../../../../../Topology/algebraic-topology/orientation-duality/fundamental-class.md)
- [Integral of a compactly supported top form](../../../differential-forms-and-integration/stokes-theorem-on-manifolds-with-boundary/integral-of-a-compactly-supported-top-form.md)

## Proof depends on

- [Unoriented and oriented smooth cobordism rings](smooth-cobordism-rings.md)
- [Pontryagin classes via Chern–Weil theory](../../../vector-bundles/local-coordinates-of-smooth-bundle-sections/chern-weil-and-characteristic-classes/pontryagin-classes-via-chern-weil.md)
- [De Rham's theorem](../../../differential-forms-and-integration/compactly-supported-forms-and-duality/de-rham-cohomology/de-rham-theorem.md)
- [Stokes’ theorem for a smooth manifold with boundary](../../../differential-forms-and-integration/stokes-theorem-on-manifolds-with-boundary/stokes-for-a-smooth-manifold-with-boundary.md)
- [The relative fundamental class of an oriented compact manifold](../../../../../../Topology/algebraic-topology/orientation-duality/relative-fundamental-class.md)

## Sources

- J. W. Milnor and J. D. Stasheff, [*Characteristic Classes*](https://doi.org/10.1515/9781400881826), Princeton University Press, 1974, Ch. 4 (Theorem 4.9), Ch. 15 (integral Pontryagin classes), and Ch. 17 (Theorem 17.1), pp. 52–53, 174–180, and 185–186.
- L. S. Pontryagin, *Characteristic cycles on differentiable manifolds*, Mat. Sb. 21 (63) (1947), 233–284.
