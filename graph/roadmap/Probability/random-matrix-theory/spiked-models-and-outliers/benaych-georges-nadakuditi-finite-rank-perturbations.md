# Benaych-Georges-Nadakuditi theorem on finite-rank perturbations

For a finite-rank perturbation of a large unitarily invariant random matrix, each perturbation strength above an explicit threshold creates an outlier eigenvalue at a location given by the inverse Cauchy transform, with an explicit eigenvector overlap.

**Theorem (Benaych-Georges and Nadakuditi).** Let $X_n$ be $n\times n$ Hermitian random matrices whose empirical spectral distribution converges almost surely to a compactly supported probability measure $\mu$, and whose smallest and largest eigenvalues converge almost surely to $a=\inf\operatorname{supp}\mu$ and $b=\sup\operatorname{supp}\mu$. Let $P_n=\sum_{i=1}^r\theta_iu_iu_i^*$ with fixed $r$, $\theta_1\ge\dots\ge\theta_r>0$ and orthonormal $u_i$, and assume one of: (i) the law of $X_n$ is unitarily invariant and $u_1,\dots,u_r$ are deterministic (or random and independent of $X_n$); or (ii) $(u_1,\dots,u_r)$ are the first $r$ columns of a Haar unitary matrix independent of $X_n$. Let $G_\mu(z)=\int(z-x)^{-1}\mu(dx)$ for $z>b$ and $G_\mu(b^+)=\lim_{z\downarrow b}G_\mu(z)\in(0,\infty]$, with the convention $1/\infty=0$. Then for each $i\le r$, the $i$-th largest eigenvalue $\tilde\lambda_i$ of $X_n+P_n$ satisfies almost surely

$$
\tilde\lambda_i\to\begin{cases}G_\mu^{-1}(1/\theta_i), & \theta_i>1/G_\mu(b^+),\\ b, & \theta_i\le1/G_\mu(b^+),\end{cases}
$$

and if $\theta_i>1/G_\mu(b^+)$ is simple, a unit eigenvector $\tilde u$ for $\tilde\lambda_i$ satisfies $|\langle\tilde u,u_i\rangle|^2\to-1/(\theta_i^2G_\mu'(\rho_i))$ with $\rho_i=G_\mu^{-1}(1/\theta_i)$, while $\langle\tilde u,u_j\rangle\to0$ for $j\ne i$.

## Expansion

Eigenvalues of $X_n+P_n$ outside the spectrum of $X_n$ are the zeros of $\det(I_r-\Theta^{1/2}U^*(z-X_n)^{-1}U\Theta^{1/2})$, an $r\times r$ determinant. Unitary invariance makes $U^*(z-X_n)^{-1}U\to G_\mu(z)I_r$ almost surely, uniformly on compact sets away from $[a,b]$, so the outliers converge to solutions of $G_\mu(z)=1/\theta_i$; the eigenvector overlap follows from differentiating the resolvent identity. Pages needed: the determinant identity for low-rank perturbations and the isotropic limit of quadratic forms of resolvents with Haar vectors.

## Depends on

- [Stieltjes transform of a probability measure](../../high-dimensional-probability/wigner-s-semicircle-law/spectral-laws-and-dyson-bm/stieltjes-transform-and-inversion.md)
- [Asymptotic freeness of Haar-unitary matrices and spectral sums](../../high-dimensional-probability/free-probability/free-convolution-and-asymptotic-freeness/asymptotic-freeness-haar-unitary-matrices.md)

## Proof depends on

- [Stieltjes transform of a probability measure](../../high-dimensional-probability/wigner-s-semicircle-law/spectral-laws-and-dyson-bm/stieltjes-transform-and-inversion.md)
- [Asymptotic freeness of Haar-unitary matrices and spectral sums](../../high-dimensional-probability/free-probability/free-convolution-and-asymptotic-freeness/asymptotic-freeness-haar-unitary-matrices.md)
- [Spiked Wigner model and the BBP spectral phase transition](../../../StatisticalMechanics/spin-glasses/amp-and-bayes-optimal-inference/spiked-wigner-model-and-bbp-spectral-transition.md)

## Sources

- F. Benaych-Georges and R. R. Nadakuditi, The eigenvalues and eigenvectors of finite, low rank perturbations of large random matrices, Advances in Mathematics 227(1) (2011), 494-521, main theorems on eigenvalues and eigenvectors, <https://doi.org/10.1016/j.aim.2011.02.007>
- F. Benaych-Georges and R. R. Nadakuditi, The singular values and vectors of low rank perturbations of large rectangular random matrices, Journal of Multivariate Analysis 111 (2012), 120-135, main theorems, <https://doi.org/10.1016/j.jmva.2012.04.019>
