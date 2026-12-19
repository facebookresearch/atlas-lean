# Khovanov homology detects the unknot (Kronheimer-Mrowka)

An oriented smooth knot $K \subset S^3$ is ambient isotopic to the unknot if and only if its reduced Khovanov homology has rank one.

**Theorem (Kronheimer-Mrowka 2011, Theorem 1.1).** Let $K$ be a smooth knot in $\mathbb{R}^3$ (equivalently $S^3$). Then $K$ is unknotted if and only if

$$
\operatorname{rank}_{\mathbb{Z}} \widetilde{\operatorname{Kh}}(K; \mathbb{Z}) = 1,
$$

equivalently $\widetilde{\operatorname{Kh}}(K; \mathbb{Z}) \cong \mathbb{Z}$ (supported in bidegree $(0, 0)$). Reduced integral Khovanov homology is therefore a complete unknot detector.

## Depends on

- [Reduced Khovanov homology of a based link](reduced-khovanov-homology.md)
- [Khovanov homology of the unknot and positive Hopf link](khovanov-homology-unknot-and-hopf-link.md)
- [Oriented smooth knot](../knots-links-and-ambient-isotopy/knot.md)
- [Unknotted knot](../quadrisecant-theorem/is-unknotted.md)

## Proof depends on

- [Reduced Khovanov homology of a based link](reduced-khovanov-homology.md)
- [Khovanov homology of the unknot and positive Hopf link](khovanov-homology-unknot-and-hopf-link.md)
- [Reduced singular instanton homology of a marked link](reduced-singular-instanton-homology.md)
- [Kronheimer–Mrowka spectral sequence for reduced Khovanov cohomology](reduced-khovanov-instanton-spectral-sequence.md)

## Expansion

The marked-link definition specifies the data for $I^\natural(K)$, and the marked-unlink calculation supplies the vertex groups and saddle maps for the spectral sequence from the mirror's reduced Khovanov cohomology to $I^\natural(K)$. To complete the proof, develop the underlying singular instanton Floer construction, derive the rank comparison, and establish the identification with sutured instanton homology of the knot exterior and the rank obstruction for nontrivial knots.

## Sources

- P. B. Kronheimer and T. S. Mrowka, *Khovanov homology is an unknot-detector*, Publ. Math. Inst. Hautes Études Sci. 113 (2011), 97-208, Theorem 1.1, [doi:10.1007/s10240-010-0030-y](https://doi.org/10.1007/s10240-010-0030-y).
