# Elliptic law

Random matrices whose symmetric entry pairs have correlation rho have eigenvalues asymptotically uniform on an ellipse with semi-axes 1+rho and 1-rho, interpolating between the circular and semicircle laws.

**Theorem (elliptic law; Nguyen and O'Rourke).** Let $\rho\in(-1,1)$, let $(\xi_1,\xi_2)$ be a real random vector with $E\xi_1=E\xi_2=0$, $E\xi_1^2=E\xi_2^2=1$ and $E\xi_1\xi_2=\rho$, and let $\zeta$ be a real random variable with $E\zeta=0$ and $E\zeta^2<\infty$. For each $n$ let $X_n=(x_{ij})$ be an $n\times n$ real random matrix such that $\{x_{ii}\}\cup\{(x_{ij},x_{ji}):i<j\}$ are independent, each pair $(x_{ij},x_{ji})$, $i<j$, is a copy of $(\xi_1,\xi_2)$, and each diagonal entry $x_{ii}$ is a copy of $\zeta$, with the same laws for all $n$. Then the empirical eigenvalue distribution of $X_n/\sqrt n$ converges almost surely to the uniform probability measure on the ellipse

$$
\mathcal E_\rho=\Big\{x+iy\in\mathbb C:\ \frac{x^2}{(1+\rho)^2}+\frac{y^2}{(1-\rho)^2}\le1\Big\},
$$

which has density $(\pi(1-\rho^2))^{-1}$ on $\mathcal E_\rho$. For $\rho=0$ this is the circular law.

## Expansion

Girko's Hermitization reduces the claim to convergence of the singular value distributions of $X_n/\sqrt n-z$ for almost every $z$ and uniform integrability of $\log$ against them. The singular value limit is identified by a Stieltjes-transform fixed-point equation that depends on $\rho$ through the correlation of symmetric entries. Uniform integrability uses Nguyen and O'Rourke's least-singular-value bound for shifted matrices with correlated symmetric pairs (their Theorem 1.9), not the independent-entry Rudelson-Vershynin theorem, together with a bound on intermediate singular values. Pages needed: Hermitization, the $\rho$-dependent singular value limit and the least singular value bound for elliptic matrices.

## Depends on

- [Circular law for non-Hermitian i.i.d. random matrices](../../high-dimensional-probability/wigner-s-semicircle-law/spectral-laws-and-dyson-bm/circular-law-theorem.md)
- [Girko's Hermitization identity](../../high-dimensional-probability/wigner-s-semicircle-law/spectral-laws-and-dyson-bm/girko-hermitization-identity.md)

## Proof depends on

- [Circular law for non-Hermitian i.i.d. random matrices](../../high-dimensional-probability/wigner-s-semicircle-law/spectral-laws-and-dyson-bm/circular-law-theorem.md)
- [Girko's Hermitization identity](../../high-dimensional-probability/wigner-s-semicircle-law/spectral-laws-and-dyson-bm/girko-hermitization-identity.md)
- [Logarithmic potential of a planar probability measure](../../high-dimensional-probability/wigner-s-semicircle-law/spectral-laws-and-dyson-bm/logarithmic-potential-and-girko-hermitization.md)

## Sources

- H. H. Nguyen and S. O'Rourke, The elliptic law, International Mathematics Research Notices 2015(17) (2015), 7620-7689, Theorem 1.5 and the least singular value bound Theorem 1.9 (numbering of arXiv:1208.5883v4), <https://doi.org/10.1093/imrn/rnu174>
