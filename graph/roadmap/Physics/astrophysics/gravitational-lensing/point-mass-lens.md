# Images and magnifications of a point-mass lens

A point-mass lens images every source off the optical axis twice, at $\theta_\pm = \tfrac12(\beta \pm \sqrt{\beta^2 + 4\theta_E^2})$; the magnifications are $(1 - \theta_E^4/\theta_\pm^4)^{-1}$, they sum to $1$, and their absolute values sum to $(u^2 + 2)/(u\sqrt{u^2 + 4})$ with $u = |\beta|/\theta_E$.

Let $\theta_E > 0$ (for a lens of mass $M$ at angular-diameter distances $D_d$, $D_s$, $D_{ds}$, $\theta_E^2 = 4GMD_{ds}/(c^2D_dD_s)$) and consider the thin-lens map of a point mass on $\mathbb R^2 \setminus \{0\}$,

$$\beta(\theta) = \theta - \theta_E^2\,\frac{\theta}{|\theta|^2} .$$

For a source position $\beta_0 \ne 0$, write $\beta_0 = b\,e$ with $b = |\beta_0| > 0$ and $|e| = 1$. Then $\beta(\theta) = \beta_0$ has exactly two solutions, $\theta_\pm = t_\pm e$ with

$$t_\pm = \tfrac12\big(b \pm \sqrt{b^2 + 4\theta_E^2}\big), \qquad t_+ > \theta_E, \quad -\theta_E < t_- < 0 .$$

For $\beta_0 = 0$ the solutions form the Einstein ring $|\theta| = \theta_E$. The Jacobian determinant is $\det D\beta(\theta) = 1 - \theta_E^4/|\theta|^4$, so the magnifications are $\mu_\pm = (1 - \theta_E^4/t_\pm^4)^{-1}$, with $\mu_+ > 1$ and $\mu_- < 0$, and with $u = b/\theta_E$

$$\mu_+ + \mu_- = 1, \qquad |\mu_+| + |\mu_-| = \frac{u^2 + 2}{u\sqrt{u^2 + 4}} .$$

As $u \to \infty$ the outer image tends to the source with $\mu_+ \to 1$ and the inner image is demagnified, $\mu_- \to 0$.

## Depends on

None.

## Proof depends on

None.

## Background

- [Magnification of a thin gravitational lens from its convergence and shear](magnification-from-convergence-and-shear.md): an alternative way to compute the magnifications, used in the Expansion.

## Expansion

The map preserves the line through $0$ and $\beta_0$ and every solution lies on it, reducing to $t^2 - bt - \theta_E^2 = 0$. The lens map is $\theta - \nabla\psi$ for $\psi = \theta_E^2\ln|\theta|$, which is harmonic off the origin, so $\kappa = 0$ and $|\gamma| = \theta_E^2/|\theta|^2$; the magnification page then gives $\mu = 1/(1 - |\gamma|^2)$. With $x_\pm = t_\pm^2/\theta_E^2$, which satisfy $x_+x_- = 1$ and $x_+ + x_- = u^2 + 2$, the two sums are algebra. The source gives the same formulas from $\mu = (\theta/\beta)(d\theta/d\beta)$ for circularly symmetric lenses.

## Sources

- R. Narayan and M. Bartelmann, *Lectures on Gravitational Lensing*, [arXiv:astro-ph/9606001v2](https://arxiv.org/abs/astro-ph/9606001v2), 1997, Section 2.1.4 and Section 2.1.5, Eqs. (20)–(28).
