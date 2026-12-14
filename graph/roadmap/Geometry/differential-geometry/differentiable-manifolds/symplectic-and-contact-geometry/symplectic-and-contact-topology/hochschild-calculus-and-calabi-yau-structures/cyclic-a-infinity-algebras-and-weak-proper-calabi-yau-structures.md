# Cyclic $A_\infty$-algebras and proper Calabi–Yau pairings

A cyclic $A_\infty$-structure pairs morphisms via a strictly symmetric nondegenerate inner product invariant under cyclic permutation of all inputs of $\mu^d$, while a proper (right) $n$-Calabi–Yau structure encodes this Poincaré duality homotopically through a dual cyclic homology trace.

Let $\mathcal A$ be a proper cohomologically unital $A_\infty$-category over a field $\mathbb K$ and let $n \in \mathbb Z$.

1. **Strict cyclic $A_\infty$-structure:** A **cyclic $A_\infty$-structure of dimension $n$** on $\mathcal A$ consists of a nondegenerate graded-symmetric bilinear pairing $\langle \cdot, \cdot \rangle : \hom_{\mathcal A}(Y, X) \otimes_{\mathbb K} \hom_{\mathcal A}(X, Y) \to \mathbb K[-n]$ of degree $-n$ (meaning $\langle a, b \rangle = (-1)^{|a||b|}\langle b, a \rangle$ and $\langle a, b \rangle = 0$ unless $|a| + |b| = n$) satisfying strict cyclic invariance for every $d \ge 1$ and all homogeneous composable morphisms $(a_d, \dots, a_0)$:

$$
\langle \mu^d(a_d, \dots, a_1), a_0 \rangle = (-1)^{\|a_0\|(\sum_{j=1}^d \|a_j\|)} \langle \mu^d(a_{d-1}, \dots, a_0), a_d \rangle.
$$

2. **Weak proper (right) $n$-Calabi–Yau structure:** A **weak proper $n$-Calabi–Yau structure** on $\mathcal A$ is a linear functional $[\tau] \in HH_n(\mathcal A)^\vee = \operatorname{Hom}_{\mathbb K}(HH_n(\mathcal A), \mathbb K)$ (equivalently, a bimodule quasi-isomorphism $\mathcal A_\Delta \xrightarrow{\sim} \mathcal A_\Delta^\vee[-n]$, where $\mathcal A_\Delta^\vee(X, Y) = \hom_{\mathcal A}(Y, X)^\vee$) such that for every pair of objects $X, Y \in \operatorname{Ob}(\mathcal A)$ the induced Poincaré pairing

$$
H^k(\hom_{\mathcal A}(Y, X)) \otimes_{\mathbb K} H^{n-k}(\hom_{\mathcal A}(X, Y)) \xrightarrow{\;\mu^2\;} H^n(\hom_{\mathcal A}(X, X)) \xrightarrow{\;\tau\;} \mathbb K
$$

is nondegenerate.

3. **Right (proper) $n$-Calabi–Yau structure:** A **right $n$-Calabi–Yau structure** is a cyclic homology functional $\tilde\tau \in HC_n(\mathcal A)^\vee$ whose pullback to $HH_n(\mathcal A)^\vee$ along the canonical map $HH_*(\mathcal A) \to HC_*(\mathcal A)$ is a weak proper $n$-Calabi–Yau structure. On $D^\pi(\mathcal A)$, any weak proper $n$-Calabi–Yau structure identifies the Serre functor with the shift $[n]$.

## Depends on

- [Homologically smooth and proper $A_\infty$-categories](homologically-smooth-and-proper-a-infinity-categories.md)
- [Hochschild chain complex and cyclic bar model of an $A_\infty$-category](hochschild-chain-complex-of-an-a-infinity-category.md)
- [Dg cy category data](../../../../../../AlgebraicGeometry/derived-algebraic-geometry/calabi-yau-structures-and-cyclic-homology-of-dg/relative-calabi-yau-foundations/dg-cy-category-data.md)

## Proof depends on

- [Homologically smooth and proper $A_\infty$-categories](homologically-smooth-and-proper-a-infinity-categories.md)
- [Hochschild chain complex and cyclic bar model of an $A_\infty$-category](hochschild-chain-complex-of-an-a-infinity-category.md)
- [Dg cy category data](../../../../../../AlgebraicGeometry/derived-algebraic-geometry/calabi-yau-structures-and-cyclic-homology-of-dg/relative-calabi-yau-foundations/dg-cy-category-data.md)

## Sources

- M. Kontsevich and Y. Soibelman, *Notes on $A_\infty$-algebras, $A_\infty$-categories and non-commutative geometry*, Springer, 2009, §10.1–10.2, [doi:10.1007/978-3-540-68030-7_6](https://doi.org/10.1007/978-3-540-68030-7_6).
- K. Costello, *Topological conformal field theories and Calabi–Yau categories*, Adv. Math. 210 (2007), 165–214, §7, [doi:10.1016/j.aim.2006.06.004](https://doi.org/10.1016/j.aim.2006.06.004).
- C. Brav and T. Dyckerhoff, *Relative Calabi–Yau structures*, Compos. Math. 155 (2019), 372–412, §3.1, [doi:10.1112/s0010437x19007024](https://doi.org/10.1112/s0010437x19007024).
