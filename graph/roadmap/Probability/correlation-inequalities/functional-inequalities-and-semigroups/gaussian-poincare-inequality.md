# Gaussian Poincaré inequality

The standard Gaussian measure satisfies the Poincaré inequality with constant one in every dimension: the variance of a function is at most the expected squared norm of its gradient.

**Theorem (Gaussian Poincaré inequality).** Let $\gamma_n$ be the standard Gaussian measure on $\mathbb{R}^n$. For every locally Lipschitz $f:\mathbb{R}^n\to\mathbb{R}$ with $\int|\nabla f|^2d\gamma_n<\infty$, $f\in L^2(\gamma_n)$ and

$$
\operatorname{Var}_{\gamma_n}(f)\le\int_{\mathbb{R}^n}|\nabla f|^2\,d\gamma_n ,
$$

with equality if and only if $f$ is affine, $f(x)=a+\langle b,x\rangle$. The constant $1$ is the spectral gap of the Ornstein-Uhlenbeck operator $Lf=\Delta f-\langle x,\nabla f\rangle$ and does not depend on $n$.

## Expansion

Expand $f$ in the orthonormal Hermite basis $(H_\alpha)$ of $L^2(\gamma_n)$: $\operatorname{Var}(f)=\sum_{|\alpha|\ge1}\hat f_\alpha^2$ while $\int|\nabla f|^2d\gamma_n=\sum_\alpha|\alpha|\hat f_\alpha^2$, so the inequality holds with equality exactly when only degree-one coefficients appear. An alternative proof uses the Ornstein-Uhlenbeck semigroup and the commutation $\nabla P_tf=e^{-t}P_t\nabla f$. Pages needed: the multivariate Hermite basis and the gradient formula in it; Chernoff's one-dimensional proof via Hermite expansion.

## Depends on

- [Standard Gaussian measure via its density](../../distributions/continuous/multivariate-normal-distribution/gaussian-density/std-gaussian-density-measure.md)

## Proof depends on

- [Standard Gaussian measure via its density](../../distributions/continuous/multivariate-normal-distribution/gaussian-density/std-gaussian-density-measure.md)
- [Hermite expansion of the Gaussian likelihood ratio](../../statistical-estimation/minimax-lower-bounds/low-degree-likelihood-ratio-method/hermite-expansion-of-likelihood-ratio.md)

## Sources

- H. Chernoff, A note on an inequality involving the normal distribution, Annals of Probability 9(3) (1981), 533-535, main theorem, <https://doi.org/10.1214/aop/1176994428>
- D. Bakry, I. Gentil and M. Ledoux, Analysis and Geometry of Markov Diffusion Operators, Grundlehren der mathematischen Wissenschaften 348, Springer (2014), Chapter 4 (Poincaré Inequalities), <https://doi.org/10.1007/978-3-319-00227-9>
