# Harmonic-mean covariance along chordal SLE4

Let $(g_t)$ be the chordal $\mathrm{SLE}_4$ Loewner maps in the upper half-plane, driven by $W_t=2B_t$ for standard Brownian motion $B$. Write $H_t=\mathbb H\setminus K_t$ for the remaining domain. Use the Dirichlet inner product $\frac{1}{2\pi}\int \nabla f\cdot\nabla g$, and let $G_t$ be the corresponding zero-boundary Green kernel on $H_t$. Set $\lambda=\pi/2$ and, for $z\in H_t$, put

$$
m_t(z)=\lambda\left(1-\frac{2}{\pi}\arg(g_t(z)-W_t)\right),
$$

where the argument lies in $(0,\pi)$. For real test functions $\rho$ and $\sigma$ smooth and compactly supported in $\mathbb H$, define $M_t^\rho=\int_{H_t} m_t(z)\rho(z)\,dz$ and $E_t(\rho,\sigma)=\iint_{H_t\times H_t}\rho(z)G_t(z,w)\sigma(w)\,dz\,dw$, with planar area measure in these integrals. Before the hull meets the supports the pairings are continuous local martingales, with covariation

$$
\langle M^\rho,M^\sigma\rangle_t = E_0(\rho,\sigma)-E_t(\rho,\sigma).
$$

Thus the variation of the harmonic mean replaces the Green covariance lost when the domain shrinks. For $\rho=\sigma$ the right side is the decrease in Dirichlet electrostatic energy of the test function, not the Dirichlet norm of the harmonic mean itself.

## Depends on

- [Chordal Schramm–Loewner evolution](../../../Analysis/complex-analysis/geometric-function-theory/loewner-equation/basic-objects-of-the-chordal-loewner-equation/is-chordal-sle.md).
- [Planar Dirichlet inner product and Green's function](../../random-fields/gaussian-free-field/continuum-dirichlet-inner-product-and-green-function.md).
- [Quadratic variation of continuous local martingales](../../martingales/quadratic-variation-of-continuous-local-martingales/quadratic-variation-process-m-for-continuous-loc.md).

## Proof depends on

- [Multidimensional Itô formula and covariation](../../stochastic-calculus/it-s-formula/multidimensional-ito-formula-and-covariation.md).
- [Conformal invariance of the planar Dirichlet inner product and Green's function](../../random-fields/gaussian-free-field/conformal-invariance-of-dirichlet-inner-product-and-green-function.md).

## Proof

For the pointwise calculation, applying Itô's formula to $\log(g_t(z)-W_t)$ cancels the drift when the Brownian coefficient is $2$. The product of the two harmonic-mean pairings plus $E_t(\rho,\sigma)$ is a local martingale: use the pointwise Green-function identity and integrate against the tests. Subtracting its martingale part identifies the covariation, which starts at zero. The source uses the Dirichlet product without $1/(2\pi)$; multiplying its field and harmonic mean by $\sqrt{2\pi}$ and its Green covariance by $2\pi$ gives this normalization.

## Sources

- O. Schramm and S. Sheffield, [*A contour line of the continuum Gaussian free field*](https://doi.org/10.1007/s00440-012-0449-9), *Probability Theory and Related Fields* 157 (2013), 47–80. [Author manuscript](https://arxiv.org/abs/1008.2447v1), §2.2, Lemma 2.5 and equation (2.3) for the pointwise calculation, and Lemma 2.6, equations (2.5)–(2.7), for the tested covariance identity.
