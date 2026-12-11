# Worked companion: Jones polynomial and Khovanov homology of the figure-eight knot 4_1

The amphichiral figure-eight knot $4_1$ has palindromic Jones polynomial $V_{4_1}(t) = t^{-2} - t^{-1} + 1 - t + t^2$, unnormalized polynomial $\widehat{J}_{4_1}(q) = q^{-5} + q^5$, and symmetric six-dimensional rational Khovanov homology.

**Theorem.** Let $D$ be the standard $4$-crossing alternating diagram of the figure-eight knot $4_1$ (the closure of the $3$-strand braid $\sigma_1 \sigma_2^{-1} \sigma_1 \sigma_2^{-1}$), which has $c(D) = 4$, $n_+(D) = 2$, $n_-(D) = 2$, and writhe $w(D) = 0$. Across its $2^4 = 16$ Kauffman states:

1. The normalized Jones polynomial is $V_{4_1}(t) = t^{-2} - t^{-1} + 1 - t + t^2$ (matching $f_{4_1}(A) = A^8 - A^4 + 1 - A^{-4} + A^{-8}$ at $A = t^{-1/4}$), and the unnormalized $q$-variable Jones polynomial telescopes to

$$
\widehat{J}_{4_1}(q) = (q + q^{-1})(q^{-4} - q^{-2} + 1 - q^2 + q^4) = q^{-5} + q^5.
$$

2. The rational Khovanov homology $\operatorname{Kh}^{i,j}(4_1; \mathbb{Q})$ has six one-dimensional generators in mirror-symmetric bidegrees:

$$
\operatorname{Kh}^{i,j}(4_1; \mathbb{Q}) \cong \begin{cases} \mathbb{Q} & (i, j) \in \{(-2, -5), (-1, -1), (0, -1), (0, 1), (1, 1), (2, 5)\}, \\ 0 & \text{otherwise}, \end{cases}
$$

with graded Euler characteristic $q^{-5} - q^{-1} + q^{-1} + q - q + q^5 = q^{-5} + q^5 = \widehat{J}_{4_1}(q)$ (and integral $\mathbb{Z}/2\mathbb{Z}$ torsion in bidegrees $(-1, -3)$ and $(2, 3)$).

## Depends on

- [Jones polynomial of an oriented link](../combinatorial-link-polynomials/jones-polynomial.md)
- [Ambient-isotopy invariance of Khovanov homology](../khovanov-homology/khovanov-homology-link-invariance.md)
- [Decategorification: graded Euler characteristic equals the unnormalized Jones polynomial](../khovanov-homology/khovanov-decategorification-jones-polynomial.md)

## Proof depends on

- [Kauffman bracket state-sum polynomial](../combinatorial-link-polynomials/kauffman-bracket-polynomial.md)
- [Jones polynomial of an oriented link](../combinatorial-link-polynomials/jones-polynomial.md)
- [Khovanov bigraded cochain complex and Khovanov homology](../khovanov-homology/khovanov-bigraded-chain-complex.md)
- [Decategorification: graded Euler characteristic equals the unnormalized Jones polynomial](../khovanov-homology/khovanov-decategorification-jones-polynomial.md)

## Sources

- D. Bar-Natan, *On Khovanov's categorification of the Jones polynomial*, Algebr. Geom. Topol. 2 (2002), 337-370, Section 3.6 and Table 1, [doi:10.2140/agt.2002.2.337](https://doi.org/10.2140/agt.2002.2.337).
- W. B. R. Lickorish, *An Introduction to Knot Theory*, Springer (1997), Chapter 1 and Chapter 3, [doi:10.1007/978-1-4612-0691-0](https://doi.org/10.1007/978-1-4612-0691-0).
