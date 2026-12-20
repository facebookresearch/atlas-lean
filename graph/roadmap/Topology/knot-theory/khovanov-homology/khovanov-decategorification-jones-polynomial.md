# Decategorification: graded Euler characteristic equals the unnormalized Jones polynomial

The graded Euler characteristic of the Khovanov homology of any nonempty oriented link $L$ equals its unnormalized Jones polynomial $(q + q^{-1}) V_L^{\mathrm{BN}}(q)$.

**Theorem (Khovanov 2000, Section 4.2, Proposition 9; Bar-Natan 2002, Theorem 1).** Let $L$ be a nonempty oriented smooth link in $\mathbb{R}^3$ and $D$ any diagram of $L$ with $n_+ = n_+(D)$ and $n_- = n_-(D)$. Define the *graded Euler characteristic* of $\operatorname{Kh}(L)$ by

$$
\chi_q(\operatorname{Kh}(L)) = \sum_{i, j \in \mathbb{Z}} (-1)^i q^j \dim_{\mathbb{Q}} \operatorname{Kh}^{i,j}(L; \mathbb{Q}) = \sum_{i, j \in \mathbb{Z}} (-1)^i q^j \operatorname{rank}_{\mathbb{Z}} \operatorname{Kh}^{i,j}(L; \mathbb{Z}).
$$

Then:

$$
\chi_q(\operatorname{Kh}(L)) = \widehat{J}_L(q) = (q + q^{-1}) V_L^{\mathrm{BN}}(q) = (q + q^{-1}) V_L(t)\big|_{t^{1/2} = -q}.
$$

Because each fixed-$j$ subcomplex $C^{\bullet, j}(D; \mathbb{Q})$ is bounded and finite-dimensional, its homological Euler characteristic equals its chain-level Euler characteristic, yielding

$$
\chi_q(\operatorname{Kh}(L)) = \sum_{i \in \mathbb{Z}} (-1)^i \operatorname{qdim}\bigl(C^i(D; \mathbb{Q})\bigr) = (-1)^{n_-} q^{n_+ - 2n_-} \sum_{\alpha \in \{0,1\}^c} (-q)^{|\alpha|} (q + q^{-1})^{k(\alpha)} = \widehat{J}_D(q).
$$

## Depends on

- [Ambient-isotopy invariance of Khovanov homology](khovanov-homology-link-invariance.md)
- [Jones polynomial of an oriented link](../combinatorial-link-polynomials/jones-polynomial.md)
- [Finite Length Euler Characteristic](../../../CategoryTheory/homological-algebra/complexes-and-homology/finite-homology-and-euler-characteristics/euler-characteristics-from-finite-length-homolog/finite-length-euler-characteristic.md)

## Proof depends on

- [Khovanov bigraded cochain complex and Khovanov homology](khovanov-bigraded-chain-complex.md)
- [Ambient-isotopy invariance of the writhe-normalized Kauffman polynomial](../combinatorial-link-polynomials/writhe-normalized-kauffman-polynomial.md)
- [Jones polynomial of an oriented link](../combinatorial-link-polynomials/jones-polynomial.md)
- [Finite Length Euler Characteristic](../../../CategoryTheory/homological-algebra/complexes-and-homology/finite-homology-and-euler-characteristics/euler-characteristics-from-finite-length-homolog/finite-length-euler-characteristic.md)

## Sources

- M. Khovanov, *A categorification of the Jones polynomial*, Duke Math. J. 101 (2000), no. 3, 359-426, Section 4.2, Proposition 9, [doi:10.1215/S0012-7094-00-10131-7](https://doi.org/10.1215/S0012-7094-00-10131-7).
- D. Bar-Natan, *On Khovanov's categorification of the Jones polynomial*, Algebr. Geom. Topol. 2 (2002), 337-370, Theorem 1, [doi:10.2140/agt.2002.2.337](https://doi.org/10.2140/agt.2002.2.337).
