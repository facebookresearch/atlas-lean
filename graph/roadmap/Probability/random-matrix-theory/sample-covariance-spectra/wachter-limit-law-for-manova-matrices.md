# Wachter's limit law for MANOVA matrices

The eigenvalues of the MANOVA matrix A(A+B)^{-1} built from two independent Wishart matrices have a deterministic limit law, Wachter's law, with an explicit density on an interval inside (0,1).

**Theorem (Wachter).** For each $p$ let $A_p$ and $B_p$ be independent $p\times p$ real Wishart matrices with identity covariance and $m=m(p)$, $n=n(p)$ degrees of freedom, with $p/m\to c_1\in(0,1)$ and $p/n\to c_2\in(0,1)$. Set

$$
\kappa=\frac{c_1c_2}{c_1+c_2}=\lim\frac{p}{m+n},\qquad a=\frac{c_2}{c_1+c_2}=\lim\frac{m}{m+n},\qquad\ell_\pm=\Big(\sqrt{a(1-\kappa)}\pm\sqrt{(1-a)\kappa}\Big)^2 .
$$

Then $0<\ell_-<\ell_+<1$, and the empirical spectral distribution of $A_p(A_p+B_p)^{-1}$ converges almost surely to the absolutely continuous probability measure with density

$$
w(x)=\begin{cases}\dfrac{\sqrt{(x-\ell_-)(\ell_+-x)}}{2\pi\,\kappa\,x(1-x)}, & \ell_-\le x\le\ell_+,\\ 0, & \text{otherwise},\end{cases}
$$

which has mean $a$ and no atoms. In free probability terms, $w$ is the distribution of $PQP$ in the compressed space $(P\mathcal AP,\kappa^{-1}\tau)$, where $P,Q$ are free projections in a tracial probability space $(\mathcal A,\tau)$ with $\tau(P)=\kappa$ and $\tau(Q)=a$.

## Expansion

Write $A_p+B_p=X^\top X$ for an $(m+n)\times p$ standard Gaussian matrix $X$ and $A_p=X^\top QX$ with $Q$ the coordinate projection onto the first $m$ rows. Then $A_p(A_p+B_p)^{-1}$ is similar to $U^\top QU$ with $U=X(X^\top X)^{-1/2}$, whose columns span a uniformly random $p$-dimensional subspace; so the eigenvalues are those of $PQP$ restricted to the range of the Haar-distributed projection $P=UU^\top$. Asymptotic freeness of $P$ and $Q$ gives the free-compression description, and its Cauchy transform solves a quadratic equation whose solution is $w$. An alternative route, Wachter's original proof, works with the multivariate $F$ matrix $B_p^{-1/2}A_pB_p^{-1/2}$, identifies its limit with a Marchenko-Pastur-type law combined through a Silverstein equation, and transfers by $y\mapsto y/(1+y)$; only this route uses the Marchenko-Pastur theorem. Pages needed: Haar-distributed projections, the free compression of two free projections and the explicit Cauchy transform computation.

## Depends on

- [Free random variables](../../high-dimensional-probability/free-probability/are-free.md)
- [Nica-Speicher free compression and free convolution powers](../free-probability-and-strong-convergence/nica-speicher-free-compression.md)

## Proof depends on

- [Free random variables](../../high-dimensional-probability/free-probability/are-free.md)
- [Nica-Speicher free compression and free convolution powers](../free-probability-and-strong-convergence/nica-speicher-free-compression.md)
- [Asymptotic freeness of Haar-unitary matrices and spectral sums](../../high-dimensional-probability/free-probability/free-convolution-and-asymptotic-freeness/asymptotic-freeness-haar-unitary-matrices.md)
- [Marchenko–Pastur theorem for sample covariance matrices](../../high-dimensional-probability/wigner-s-semicircle-law/spectral-laws-and-dyson-bm/marchenko-pastur-law-for-sample-covariance.md)

## Sources

- K. W. Wachter, The limiting empirical measure of multiple discriminant ratios, Annals of Statistics 8(5) (1980), 937-957, main theorem, <https://doi.org/10.1214/aos/1176345134>
- I. M. Johnstone, Multivariate analysis and Jacobi ensembles: largest eigenvalue, Tracy-Widom limits and rates of convergence, Annals of Statistics 36(6) (2008), 2638-2716, Section 2.2 (limiting empirical spectrum), <https://doi.org/10.1214/08-AOS605>
