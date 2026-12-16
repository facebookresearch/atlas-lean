# Structure theorem: s_max(K) = s_min(K) + 2 and integrality of s(K)

For every smooth knot $K$, the two Lee filtration jumps satisfy $s_{\max}(K) = s_{\min}(K) + 2$ and are odd integers, so Rasmussen's invariant $s(K) = s_{\min}(K) + 1 = s_{\max}(K) - 1$ is always an even integer, with $s(U) = 0$ for the unknot.

**Theorem (Rasmussen 2010, Section 3.1).** Let $K$ be a smooth oriented knot with canonical Lee basis $[\mathfrak{s}_o], [\mathfrak{s}_{\bar{o}}] \in H_{\mathrm{Lee}}^0(K)$. Then:

1. The quantum grading on $C_{\mathrm{Lee}}(D)$ decomposes mod $4$ into two direct-summand subcomplexes $C_{\mathrm{Lee}}(D) = C_1(D) \oplus C_3(D)$ supported in quantum degrees $j \equiv 1 \pmod 4$ and $j \equiv 3 \pmod 4$, respectively, and the two linear combinations $[\mathfrak{s}_o] + [\mathfrak{s}_{\bar{o}}]$ and $[\mathfrak{s}_o] - [\mathfrak{s}_{\bar{o}}]$ each lie in distinct mod-$4$ summands.
2. Their filtration degrees satisfy

$$
s_{\max}(K) = s_{\min}(K) + 2,
$$

with $s([\mathfrak{s}_o]) = s([\mathfrak{s}_{\bar{o}}]) = s_{\min}(K)$ and one of $[\mathfrak{s}_o] \pm [\mathfrak{s}_{\bar{o}}]$ realizing $s_{\max}(K)$ while the other realizes $s_{\min}(K)$.
3. Both $s_{\min}(K)$ and $s_{\max}(K)$ are odd integers, and therefore

$$
s(K) = s_{\min}(K) + 1 = s_{\max}(K) - 1 \in 2\mathbb{Z}.
$$

For the unknot $U$, $s_{\min}(U) = -1$, $s_{\max}(U) = +1$, and $s(U) = 0$.

## Depends on

- [Rasmussen invariants s_min, s_max, and s(K)](rasmussen-s-min-s-max-and-s-invariant.md)

## Proof depends on

- [Rasmussen invariants s_min, s_max, and s(K)](rasmussen-s-min-s-max-and-s-invariant.md)
- [Lee canonical orientation generators](lee-canonical-orientation-generators.md)
- [Khovanov homology of the unknot and positive Hopf link](../khovanov-homology/khovanov-homology-unknot-and-hopf-link.md)

## Sources

- J. Rasmussen, *Khovanov homology and the slice genus*, Invent. Math. 182 (2010), no. 2, 419-447, Section 3.1, [doi:10.1007/s00222-010-0275-6](https://doi.org/10.1007/s00222-010-0275-6).
