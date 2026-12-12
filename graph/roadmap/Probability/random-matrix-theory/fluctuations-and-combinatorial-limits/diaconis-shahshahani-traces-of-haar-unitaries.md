# Diaconis-Shahshahani theorem on traces of Haar unitaries

Joint moments of traces of powers of a Haar unitary matrix coincide exactly, in a range of low degrees, with those of independent complex Gaussians scaled by the square roots of the powers.

**Theorem (Diaconis and Shahshahani).** Let $U$ be Haar distributed on $U(n)$, and let $a=(a_1,\dots,a_k)$, $b=(b_1,\dots,b_k)$ be tuples of nonnegative integers with $\sum_jja_j\le n$ and $\sum_jjb_j\le n$. Then

$$
E\Big[\prod_{j=1}^k\big(\operatorname{Tr}U^j\big)^{a_j}\,\overline{\big(\operatorname{Tr}U^j\big)}^{\,b_j}\Big]=\delta_{ab}\prod_{j=1}^kj^{a_j}a_j! ,
$$

which equals the corresponding mixed moment of $(\sqrt j\,Z_j)_{j\le k}$ for independent standard complex Gaussian variables $Z_j$ ($E|Z_j|^2=1$). Consequently, for each fixed $k$, $(\operatorname{Tr}U,\operatorname{Tr}U^2,\dots,\operatorname{Tr}U^k)$ converges in distribution to $(Z_1,\sqrt2Z_2,\dots,\sqrt kZ_k)$ as $n\to\infty$.

## Expansion

Expand $\prod_j(\operatorname{Tr}U^j)^{a_j}$ as the power-sum symmetric function $p_\lambda$ of the eigenvalues for the partition $\lambda$ with $a_j$ parts equal to $j$, and expand $p_\lambda$ in Schur functions via the character table of the symmetric group. Schur functions $s_\mu(U)$ are irreducible characters of $U(n)$ for $\ell(\mu)\le n$, so Schur orthogonality under Haar measure, valid when $|\lambda|\le n$, and the orthogonality of symmetric group characters give $\delta_{ab}z_\lambda$ with $z_\lambda=\prod_jj^{a_j}a_j!$. Convergence follows by the method of moments since complex Gaussians are determined by their moments. Pages needed: power-sum and Schur function expansions, Schur orthogonality for $U(n)$ and the Frobenius character formula.

## Depends on

- [Circular beta-ensemble, CMV matrices, and Prüfer phases](../../high-dimensional-probability/wigner-s-semicircle-law/log-correlated-characteristic-polynomials/circular-beta-ensemble-and-prufer-phases.md)
- [Strong Szegő limit theorem and linear statistics of the CUE](../../high-dimensional-probability/wigner-s-semicircle-law/log-correlated-characteristic-polynomials/strong-szego-limit-theorem-and-cue-linear-statistics.md)

## Proof depends on

- [Circular beta-ensemble, CMV matrices, and Prüfer phases](../../high-dimensional-probability/wigner-s-semicircle-law/log-correlated-characteristic-polynomials/circular-beta-ensemble-and-prufer-phases.md)
- [Strong Szegő limit theorem and linear statistics of the CUE](../../high-dimensional-probability/wigner-s-semicircle-law/log-correlated-characteristic-polynomials/strong-szego-limit-theorem-and-cue-linear-statistics.md)

## Sources

- P. Diaconis and M. Shahshahani, On the eigenvalues of random matrices, Journal of Applied Probability 31A (1994), 49-62, moment theorem for traces, <https://doi.org/10.2307/3214948>
- P. Diaconis and S. N. Evans, Linear functionals of eigenvalues of random matrices, Transactions of the American Mathematical Society 353(7) (2001), 2615-2633, <https://doi.org/10.1090/S0002-9947-01-02800-8>
