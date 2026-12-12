# Falco–Gorenstein–Shapiro mass-sheet degeneracy

Rescaling a thin lens's convergence and adding a uniform sheet of mass, while rescaling the unobservable source position, leaves all image positions, flux ratios and image shapes unchanged and rescales every time delay by the same factor. As a result, lensing observables alone determine the Hubble constant only up to this transformation, and, where the convergence is below one, positivity of the mass density turns the degeneracy into a bound.

Setting: Work in the thin-lens approximation with dimensionless angular coordinates $\theta, \beta \in \mathbb{R}^2$. A lens is given by a twice continuously differentiable potential $\psi: \mathbb{R}^2 \to \mathbb{R}$ with convergence $\kappa = \frac{1}{2} \nabla^2 \psi$; images of a source at $\beta$ are the solutions of the lens equation $\beta = \theta - \nabla\psi(\theta)$, the Jacobian is $A(\theta) = I - \mathrm{Hess}\, \psi(\theta)$ with shear $\gamma = (\gamma_1, \gamma_2)$ defined by $A = \begin{pmatrix} 1 - \kappa - \gamma_1 & -\gamma_2 \\ -\gamma_2 & 1 - \kappa + \gamma_1 \end{pmatrix}$, the magnification is $\mu = 1/\det A$, and the Fermat potential is $\phi(\theta; \beta) = \frac{1}{2}|\theta - \beta|^2 - \psi(\theta)$. The time delay between images $\theta_i$ and $\theta_j$ is

$$\Delta t_{ij} = \frac{D_{\Delta t}}{c}\left[\phi(\theta_i; \beta) - \phi(\theta_j; \beta)\right], \qquad D_{\Delta t} = (1 + z_d)\frac{D_d D_s}{D_{ds}},$$

where $z_d$ is the lens redshift and $D_d$, $D_s$, $D_{ds}$ are angular-diameter distances, each proportional to $c/H_0$ at fixed redshifts and fixed dimensionless cosmological parameters. For $\lambda \in \mathbb{R} \setminus \{0\}$ define the transformed lens and source

$$\psi_\lambda(\theta) = \lambda\, \psi(\theta) + \frac{1 - \lambda}{2}|\theta|^2, \qquad \kappa_\lambda = \lambda\, \kappa + (1 - \lambda), \qquad \beta_\lambda = \lambda\, \beta.$$

**Theorem (Falco–Gorenstein–Shapiro 1985).** For every $\lambda \ne 0$:

1. $\theta$ solves the lens equation for $(\psi, \beta)$ if and only if it solves the lens equation for $(\psi_\lambda, \beta_\lambda)$, so the image positions coincide.
2. $A_\lambda = \lambda A$; hence at regular images, those with $\det A \ne 0$, $\mu_\lambda = \mu/\lambda^2$ and all magnification ratios are unchanged, and wherever $\kappa \ne 1$ the reduced shear $\gamma/(1 - \kappa)$, which determines image shapes, is defined and unchanged.
3. $\phi_\lambda(\theta; \beta_\lambda) = \lambda\, \phi(\theta; \beta) + \frac{\lambda^2 - \lambda}{2}|\beta|^2$, so all Fermat-potential differences between images are multiplied by $\lambda$.
4. Consequently, for $\lambda > 0$, so that distances and the Hubble constant stay positive, the observed image positions, flux ratios, image shapes and time delays are reproduced by the lens $\kappa_\lambda$ with $D_{\Delta t}$ replaced by $D_{\Delta t}/\lambda$, that is with $H_0$ replaced by $\lambda H_0$. Requiring $\kappa_\lambda \ge 0$ means $\lambda\,(1 - \kappa(\theta)) \le 1$ for every $\theta$. Where $\kappa < 1$ this bounds $\lambda$, and so the Hubble constant $\lambda H_0$, from above; if $\kappa \ge 1$ everywhere, for instance for $\kappa$ identically $1$, it gives no bound.

## Depends on

- [Thin-lens magnification](thin-lens-magnification.md)
- [Magnification from convergence and shear](magnification-from-convergence-and-shear.md)

## Proof depends on

- [Thin-lens magnification](thin-lens-magnification.md)
- [Magnification from convergence and shear](magnification-from-convergence-and-shear.md)

## Expansion

1. Compute $\nabla\psi_\lambda = \lambda \nabla\psi + (1 - \lambda)\theta$ and $\mathrm{Hess}\, \psi_\lambda = \lambda\, \mathrm{Hess}\, \psi + (1 - \lambda) I$, and hence $\kappa_\lambda = \lambda \kappa + (1 - \lambda)$ and $\gamma_\lambda = \lambda \gamma$.
2. Show $\theta - \nabla\psi_\lambda(\theta) = \lambda\left(\theta - \nabla\psi(\theta)\right)$, which gives the equivalence of the lens equations.
3. Show $A_\lambda = \lambda A$ and $\det A_\lambda = \lambda^2 \det A$, and derive the statements on magnifications, their ratios (where $\det A \ne 0$) and, where $\kappa \ne 1$, the reduced shear $\gamma_\lambda/(1 - \kappa_\lambda) = \gamma/(1 - \kappa)$.
4. Expand $\phi_\lambda(\theta; \lambda\beta)$ and collect terms to obtain the affine relation with $\phi(\theta; \beta)$, whose additive constant does not depend on $\theta$.
5. Combine with the time-delay formula and $D_{\Delta t} \propto 1/H_0$ to obtain the rescaling of the inferred Hubble constant for $\lambda > 0$.

## Sources

- E. E. Falco, M. V. Gorenstein, I. I. Shapiro, *On model-dependent bounds on H0 from gravitational images: application to Q0957+561 A,B*, The Astrophysical Journal **289**, L1–L4 (1985). The invariance transformation (uniform sheet plus rescaling of source position and Hubble constant) leaving image positions, relative magnifications and time-delay structure unchanged, and the resulting bounds on the Hubble constant.
- P. Schneider, J. Ehlers, E. E. Falco, *Gravitational Lenses*, Springer, Astronomy and Astrophysics Library (1992; 1999 printing ISBN 978-3-540-66506-9). Thin-lens theory, Fermat potential and time delays.
