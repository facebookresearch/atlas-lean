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

## Expansion

Expand through singular instanton Floer homology: (1) construct the reduced singular instanton knot homology $I^\natural(K)$ from $SO(3)$ connections with monodromy of order $2$ along $K$; (2) build the Kronheimer-Mrowka spectral sequence whose $E_2$-page is $\widetilde{\operatorname{Kh}}(\overline{K}; \mathbb{Z})$ and which converges to $I^\natural(K)$, yielding $\operatorname{rank} I^\natural(K) \le \operatorname{rank} \widetilde{\operatorname{Kh}}(K)$; (3) relate $I^\natural(K)$ to sutured instanton Floer homology of the knot complement; and (4) apply Gabai's taut-foliation existence theorem and Kronheimer-Mrowka's non-vanishing / rank-$\ge 2$ theorem for non-trivial knots to deduce $\operatorname{rank} I^\natural(K) = 1 \implies K$ is unknotted.

## Sources

- P. B. Kronheimer and T. S. Mrowka, *Khovanov homology is an unknot-detector*, Publ. Math. Inst. Hautes Études Sci. 113 (2011), 97-208, Theorem 1.1, [doi:10.1007/s10240-010-0030-y](https://doi.org/10.1007/s10240-010-0030-y).
