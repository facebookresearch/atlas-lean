# Categorical Mukai pairing and Shklyarov's Riemann–Roch identity

Every proper $A_\infty$-category carries a canonical bilinear Mukai pairing on Hochschild homology that is nondegenerate when the category is also homologically smooth and recovers the Euler pairing of objects from their Chern characters.

Let $\mathcal A$ be a proper, cohomologically unital $A_\infty$-category over a field $\mathbb K$.

1. **Categorical Mukai pairing:** Using the Künneth isomorphism $HH_*(\mathcal A^{\mathrm{op}} \otimes \mathcal A) \cong HH_*(\mathcal A^{\mathrm{op}}) \otimes HH_*(\mathcal A)$, the duality isomorphism $HH_*(\mathcal A^{\mathrm{op}}) \cong HH_*(\mathcal A)$, and the functorial trace induced by the Hom-bimodule $\hom_{\mathcal A} : \mathcal A^{\mathrm{op}} \otimes \mathcal A \to \operatorname{Perf}(\mathbb K)$ (taking values in $HH_*(\operatorname{Perf}(\mathbb K)) \cong \mathbb K$), the **categorical Mukai pairing** is the degree-$0$ bilinear form

$$
\langle \cdot, \cdot \rangle_{\mathrm{Muk}} : HH_*(\mathcal A) \otimes_{\mathbb K} HH_*(\mathcal A) \longrightarrow \mathbb K.
$$

2. **Nondegeneracy and symmetry:** When $\mathcal A$ is both homologically smooth and proper, the Mukai pairing $\langle \cdot, \cdot \rangle_{\mathrm{Muk}}$ is nondegenerate and identifies $HH_*(\mathcal A)^\vee \cong HH_{-*}(\mathcal A)$.

3. **Shklyarov's Hirzebruch–Riemann–Roch identity:** For every pair of objects $X, Y \in D^\pi(\mathcal A)$ with categorical Chern characters $\operatorname{ch}(X), \operatorname{ch}(Y) \in HH_0(\mathcal A)$ (the images of $\mathrm{id}_X, \mathrm{id}_Y$ under the canonical trace maps $H^0(\hom(X, X)) \to HH_0(\mathcal A)$), the Mukai pairing computes the Euler characteristic of their morphism complex:

$$
\chi(X, Y) = \sum_{k \in \mathbb Z} (-1)^k \dim_{\mathbb K} H^k(\hom_{\mathcal A}(X, Y)) = \langle \operatorname{ch}(X), \operatorname{ch}(Y) \rangle_{\mathrm{Muk}}.
$$

## Depends on

- [Homologically smooth and proper $A_\infty$-categories](homologically-smooth-and-proper-a-infinity-categories.md)
- [Morita invariance of $A_\infty$ Hochschild cohomology and homology](morita-invariance-of-a-infinity-hochschild-invariants.md)

## Proof depends on

- [Homologically smooth and proper $A_\infty$-categories](homologically-smooth-and-proper-a-infinity-categories.md)
- [Morita invariance of $A_\infty$ Hochschild cohomology and homology](morita-invariance-of-a-infinity-hochschild-invariants.md)

## Sources

- D. Shklyarov, *Hirzebruch–Riemann–Roch-type formula for DG algebras*, Proc. Lond. Math. Soc. (3) 106 (2013), 1–32, Theorems 1.4 and 4.5, [doi:10.1112/plms/pds034](https://doi.org/10.1112/plms/pds034).
- A. Căldăraru and S. Willerton, *The Mukai pairing. I. A categorical approach*, Mosc. Math. J. 10 (2010), 629–645, §4–5, [doi:10.17323/1609-4514-2010-10-3-629-645](https://doi.org/10.17323/1609-4514-2010-10-3-629-645).
