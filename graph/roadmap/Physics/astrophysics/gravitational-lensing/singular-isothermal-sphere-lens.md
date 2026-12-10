# Lensing by a singular isothermal sphere

A singular isothermal sphere of velocity dispersion $\sigma$ deflects every ray by the same angle $4\pi(\sigma/c)^2$, so that, with the reduced deflection $\theta_E = 4\pi(\sigma/c)^2 D_{ds}/D_s$, a source within $\theta_E$ of the lens has two images separated by exactly $2\theta_E$, a source farther out has one.

Let $\sigma, c, G > 0$ and $0 < D_d < D_s$, $D_{ds} > 0$ (angular-diameter distances), and let the lens be the singular isothermal sphere $\rho(r) = \sigma^2/(2\pi G r^2)$, the inverse-square density with flat circular velocity $\sqrt 2\,\sigma$. Its surface density, projected along the line of sight, is $\Sigma(\xi) = \sigma^2/(2G\xi)$ at projected radius $\xi > 0$, and the projected mass inside $\xi$ is $\pi\sigma^2\xi/G$. In the thin-lens approximation, with the deflection of an axially symmetric lens $4G M_{\mathrm{proj}}(<\xi)/(c^2\xi)$ at $\xi = D_d|\theta|$, the lens map on $\mathbb R^2 \setminus \{0\}$ is

$$\beta(\theta) = \theta - \theta_E\,\frac{\theta}{|\theta|}, \qquad \theta_E = 4\pi\Big(\frac{\sigma}{c}\Big)^2\frac{D_{ds}}{D_s} .$$

For a source $\beta_0 = b\,e$ with $b > 0$, $|e| = 1$: if $b < \theta_E$ there are exactly two images, $\theta = (b + \theta_E)e$ and $\theta = (b - \theta_E)e$, separated by $2\theta_E$; if $b \ge \theta_E$ there is exactly one, $\theta = (b + \theta_E)e$. For $b = 0$ the images form the ring $|\theta| = \theta_E$. The convergence is $\kappa(\theta) = \theta_E/(2|\theta|)$, $\det D\beta = 1 - \theta_E/|\theta|$, and the magnifications are $\mu = |\theta|/(|\theta| - \theta_E)$, namely $1 + \theta_E/b$ and $1 - \theta_E/b$ for the two images.

## Depends on

- [A spherical system has a flat rotation curve exactly when its density falls as the inverse square of radius](../galactic-dynamics/flat-rotation-curve-and-the-singular-isothermal-sphere.md)

## Proof depends on

- [A spherical system has a flat rotation curve exactly when its density falls as the inverse square of radius](../galactic-dynamics/flat-rotation-curve-and-the-singular-isothermal-sphere.md)
- [Magnification of a thin gravitational lens from its convergence and shear](magnification-from-convergence-and-shear.md)

## Expansion

$\Sigma(\xi) = \int_{-\infty}^{\infty}\rho(\sqrt{\xi^2 + z^2})\, dz = \sigma^2/(2G\xi)$, and integrating over the disk of radius $\xi$ gives $\pi\sigma^2\xi/G$, so the deflection is the constant $4\pi\sigma^2/c^2$, reduced by $D_{ds}/D_s$. On the line through $0$ and $\beta_0$ the lens equation is $b = t - \theta_E\operatorname{sgn}(t)$, which gives the images. The lens map is $\theta - \nabla\psi$ with $\psi = \theta_E|\theta|$, whose Laplacian is $\theta_E/|\theta|$, so $\kappa = |\gamma| = \theta_E/(2|\theta|)$ and the magnification page gives $\det = 1 - \theta_E/|\theta|$.

## Sources

- R. Narayan and M. Bartelmann, *Lectures on Gravitational Lensing*, [arXiv:astro-ph/9606001v2](https://arxiv.org/abs/astro-ph/9606001v2), 1997, Section 3.1.
- J. Bovy, *Dynamics and Astrophysics of Galaxies*, open online textbook, [Section 15.1.3](https://galaxiesbook.org/chapters/III-04.-Gravitational-Lensing_1-The-lensing-equation.html) (point-mass and singular-isothermal-sphere lenses).
