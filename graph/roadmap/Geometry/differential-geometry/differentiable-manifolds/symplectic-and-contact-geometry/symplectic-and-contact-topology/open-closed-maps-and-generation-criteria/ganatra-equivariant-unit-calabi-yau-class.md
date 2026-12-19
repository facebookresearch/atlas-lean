# The equivariant Floer unit determines the smooth Calabi–Yau class

**Theorem (conditional wrapped form of Ganatra's Theorem 1.16).** Let $M$ be a $2n$-dimensional Liouville manifold over a field $k$ for which the wrapped Fukaya category $\mathcal W$, the symplectic cochain complex $SC^*(M)$ with its circle action, and the geometric $S^1$-equivariant enhancement of open–closed are defined. Assume the ordinary open–closed map $[\mathcal{OC}]\colon HH_{*-n}(\mathcal W)\to SH^*(M)$ is an isomorphism. Assume also that $\mathcal W$ is homologically smooth and that $\sigma=[\mathcal{OC}]^{-1}(\mathbf 1)$ is nondegenerate, meaning that its associated map from the shifted inverse dualizing bimodule $\mathcal W^![n]$ to the diagonal bimodule $\mathcal W_\Delta$ is a quasi-isomorphism.

Write $hS^1$ for homotopy fixed points. Let $\widetilde{\mathbf 1}\in H^0(SC^*(M)^{hS^1})$ be the geometrically specified equivariant lift of the symplectic unit: the forgetful map $H^*(SC^*(M)^{hS^1})\to SH^*(M)$ sends it to $\mathbf 1\in SH^0(M)$. The enhancement induces the map

$$
[\widetilde{\mathcal{OC}}^-]\colon HC^-_{*-n}(\mathcal W)\longrightarrow H^*(SC^*(M)^{hS^1})
$$

from negative cyclic homology. There is a unique class $\sigma^-\in HC^-_{-n}(\mathcal W)$ with $[\widetilde{\mathcal{OC}}^-](\sigma^-)=\widetilde{\mathbf 1}$, and it is a strong smooth $n$-Calabi–Yau class.

Since the ordinary map is an isomorphism on cohomology, the enhancement is a quasi-isomorphism of circle complexes. Homotopy invariance gives an isomorphism on homotopy fixed points, so the specified lift has a unique preimage. Forgetting equivariance commutes with open–closed: reduction from negative cyclic to Hochschild homology therefore sends $\sigma^-$ to $\sigma$. This is the assumed nondegenerate Hochschild class, so its negative cyclic lift gives the strong smooth structure.

## Depends on

- [The open–closed string map $\mathcal{OC} : HH_{*-n}(\mathcal F) \to QH^*(M)$ / $SH^*(W)$](open-closed-map-from-hochschild-homology.md)
- [Smooth Calabi–Yau structures and Van den Bergh duality](../hochschild-calculus-and-calabi-yau-structures/smooth-calabi-yau-structures-and-van-den-bergh-duality.md)

## Sources

- S. Ganatra, *Cyclic homology, $S^1$-equivariant Floer cohomology and Calabi–Yau structures*, Geom. Topol. 27 (2023), Theorem 1.16 and footnote 6, p. 3470, and Proposition 2.9, p. 3479, [doi:10.2140/gt.2023.27.3461](https://doi.org/10.2140/gt.2023.27.3461).
