# Silverstein-Bai generalized Marchenko-Pastur law

For sample covariance matrices with general population covariance, the empirical spectral distribution converges to a deterministic law whose Stieltjes transform solves the Silverstein equation.

**Theorem (Silverstein and Bai).** For each $N$ let $p=p(N)$ with $p/N\to c\in(0,\infty)$, let $X_N$ be a $p\times N$ matrix of independent identically distributed complex entries with $EX_{11}=0$ and $E|X_{11}|^2=1$, and let $T_N$ be a $p\times p$ nonnegative definite Hermitian matrix, independent of $X_N$, whose empirical spectral distribution converges almost surely to a deterministic probability measure $H$ on $[0,\infty)$. Let $B_N=N^{-1}T_N^{1/2}X_NX_N^*T_N^{1/2}$. Then almost surely the empirical spectral distribution of $B_N$ converges weakly to a deterministic probability measure $F^{c,H}$. The Stieltjes transform $\underline m(z)$ of the companion law $\underline F=(1-c)\delta_0+cF^{c,H}$ is, for each $z\in\mathbb C^+$, the unique solution in $\mathbb C^+$ of

$$
z=-\frac{1}{\underline m}+c\int_{[0,\infty)}\frac{t}{1+t\,\underline m}\,dH(t).
$$

For $T_N=I$ this reduces to the Marchenko-Pastur law.

## Expansion

The proof works with resolvents: by the Schur complement and rank-one perturbation formula, $\underline m_N(z)=N^{-1}\operatorname{tr}(\underline B_N-z)^{-1}$ of the companion matrix $\underline B_N=N^{-1}X_N^*T_NX_N$ satisfies the equation up to errors controlled by quadratic-form concentration $\big|x^*Ax-\operatorname{tr}A\big|$ for random vectors with independent entries. Truncation and centring of entries reduce to bounded entries, and uniqueness of the solution in $\mathbb C^+$ identifies the limit. Pages needed: Stieltjes transforms and weak convergence, the rank-one resolvent identity and the quadratic-form lemma.

## Depends on

- [Marchenko–Pastur theorem for sample covariance matrices](../../high-dimensional-probability/wigner-s-semicircle-law/spectral-laws-and-dyson-bm/marchenko-pastur-law-for-sample-covariance.md)
- [Stieltjes transform of a probability measure](../../high-dimensional-probability/wigner-s-semicircle-law/spectral-laws-and-dyson-bm/stieltjes-transform-and-inversion.md)

## Proof depends on

- [Marchenko–Pastur theorem for sample covariance matrices](../../high-dimensional-probability/wigner-s-semicircle-law/spectral-laws-and-dyson-bm/marchenko-pastur-law-for-sample-covariance.md)
- [Stieltjes transform of a probability measure](../../high-dimensional-probability/wigner-s-semicircle-law/spectral-laws-and-dyson-bm/stieltjes-transform-and-inversion.md)
- [Stieltjes transforms and weak convergence](../../high-dimensional-probability/wigner-s-semicircle-law/spectral-laws-and-dyson-bm/stieltjes-transform-weak-convergence-criterion.md)

## Sources

- J. W. Silverstein and Z. D. Bai, On the empirical distribution of eigenvalues of a class of large dimensional random matrices, Journal of Multivariate Analysis 54(2) (1995), 175-192, main theorem, <https://doi.org/10.1006/jmva.1995.1051>
- Z. Bai and J. W. Silverstein, Spectral Analysis of Large Dimensional Random Matrices, 2nd ed., Springer Series in Statistics, Springer (2010), Chapter 4 (Product of Two Random Matrices), <https://doi.org/10.1007/978-1-4419-0661-8>
