# Mirror symmetry of Rasmussen's s-invariant

Reflecting a smooth knot $K$ to its mirror image $\overline{K}$ negates Rasmussen's invariant, $s(\overline{K}) = -s(K)$, forcing $s(K) = 0$ for every amphichiral knot.

**Theorem (Rasmussen 2010, Section 3.2).** Let $K$ be an oriented smooth knot in $\mathbb{R}^3$ and let $\overline{K}$ be its mirror image under reflection in the $xy$-plane. Then:

$$
s_{\min}(\overline{K}) = -s_{\max}(K), \qquad s_{\max}(\overline{K}) = -s_{\min}(K), \qquad s(\overline{K}) = -s(K).
$$

Consequently:

1. If $K$ is *amphichiral* ($K$ is ambient isotopic to $\overline{K}$ as an oriented knot, or even as an unoriented knot since reversing knot orientation swaps $o \leftrightarrow \bar{o}$ and leaves $s(K)$ unchanged), then $s(K) = -s(K)$ and hence $s(K) = 0$.
2. Conversely, if $s(K) \ne 0$, then $K$ is chiral.

The proof uses the filtered duality isomorphism $C_{\mathrm{Lee}}(\overline{D}) \cong \operatorname{Hom}_{\mathbb{Q}}(C_{\mathrm{Lee}}(D), \mathbb{Q})$, which induces a nondegenerate pairing $H_{\mathrm{Lee}}^0(\overline{K}) \times H_{\mathrm{Lee}}^0(K) \to \mathbb{Q}$ sending $F^p H_{\mathrm{Lee}}^0(\overline{K}) \times F^q H_{\mathrm{Lee}}^0(K)$ to $0$ whenever $p + q > 0$.

## Depends on

- [Structure theorem: s_max(K) = s_min(K) + 2 and integrality of s(K)](rasmussen-s-max-equals-s-min-plus-two.md)
- [Reflection in the $xy$-plane](../knots-links-and-ambient-isotopy/reflect-z.md)
- [Chiral knot](../knots-links-and-ambient-isotopy/chiral.md)

## Proof depends on

- [Structure theorem: s_max(K) = s_min(K) + 2 and integrality of s(K)](rasmussen-s-max-equals-s-min-plus-two.md)
- [Mirror duality and disjoint-union Künneth formula for Khovanov homology](../khovanov-homology/khovanov-mirror-duality-and-disjoint-union.md)

## Sources

- J. Rasmussen, *Khovanov homology and the slice genus*, Invent. Math. 182 (2010), no. 2, 419-447, Section 3.2, [doi:10.1007/s00222-010-0275-6](https://doi.org/10.1007/s00222-010-0275-6).
