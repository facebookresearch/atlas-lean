# Khovanov homology of the unknot and positive Hopf link

The integral Khovanov homology of the unknot is free of rank $2$ in bidegrees $(0, -1)$ and $(0, 1)$, and that of the positive Hopf link $H_+$ is free of rank $4$ in bidegrees $(0, 0), (0, 2), (2, 4), (2, 6)$.

1. **Unknot $U$:** Representing $U$ by the $0$-crossing circle diagram gives $n_+ = n_- = 0$, $C^0(U; \mathbb{Z}) = A = \mathbb{Z}_{(0,1)} \oplus \mathbb{Z}_{(0,-1)}$, and $d = 0$, so

$$
\operatorname{Kh}^{i,j}(U; \mathbb{Z}) \cong \begin{cases} \mathbb{Z} & (i, j) \in \{(0, -1), (0, 1)\}, \\ 0 & \text{otherwise}, \end{cases}
$$

with $\chi_q(\operatorname{Kh}(U)) = q + q^{-1}$.
2. **Positive Hopf link $H_+$:** Representing $H_+$ as the closure of the $2$-strand positive braid $\sigma_1^2$ ($c = n_+ = 2$, $n_- = 0$, $w = +2$) gives $2^2 = 4$ states with circle counts $k(00) = 2$, $k(10) = k(01) = 1$, $k(11) = 2$. Then

$$
\operatorname{Kh}^{i,j}(H_+; \mathbb{Z}) \cong \begin{cases} \mathbb{Z} & (i, j) \in \{(0, 0), (0, 2), (2, 4), (2, 6)\}, \\ 0 & \text{otherwise}. \end{cases}
$$

## Depends on

- [Ambient-isotopy invariance of Khovanov homology](khovanov-homology-link-invariance.md)
- [Decategorification: graded Euler characteristic equals the unnormalized Jones polynomial](khovanov-decategorification-jones-polynomial.md)
- [Unlink](../knots-links-and-ambient-isotopy/unlink.md)
- [Hopf Link](../knots-links-and-ambient-isotopy/hopf-link.md)

## Proof depends on

- [Khovanov bigraded cochain complex and Khovanov homology](khovanov-bigraded-chain-complex.md)
- [Ambient-isotopy invariance of Khovanov homology](khovanov-homology-link-invariance.md)
- [Decategorification: graded Euler characteristic equals the unnormalized Jones polynomial](khovanov-decategorification-jones-polynomial.md)

## Sources

- M. Khovanov, *A categorification of the Jones polynomial*, Duke Math. J. 101 (2000), no. 3, 359-426, Section 7.6, Proposition 35 (the case $k = 2$), and Section 7.3, Corollary 11, [doi:10.1215/S0012-7094-00-10131-7](https://doi.org/10.1215/S0012-7094-00-10131-7).
