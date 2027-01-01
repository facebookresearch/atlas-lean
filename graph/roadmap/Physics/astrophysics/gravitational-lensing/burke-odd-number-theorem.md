# Burke's odd-number theorem

A smooth, transparent gravitational lens with bounded convergence and finite total mass produces an odd number of images of any point source that does not lie on a caustic. The count follows from a topological degree argument applied to the lens map. An even observed count under these hypotheses must therefore omit at least one image; the degree does not bound the flux of the omitted image.

Setting: Work in the thin-lens approximation with dimensionless angular coordinates: $\theta \in \mathbb{R}^2$ is the image position and $\beta \in \mathbb{R}^2$ the source position. Let the scaled surface mass density (convergence) $\kappa: \mathbb{R}^2 \to [0, \infty)$ be smooth, bounded and integrable, let $\psi$ be the lens potential with $\nabla^2 \psi = 2\kappa$ and deflection

$$\alpha(\theta) = \nabla\psi(\theta) = \frac{1}{\pi} \int_{\mathbb{R}^2} \kappa(\theta') \frac{\theta - \theta'}{|\theta - \theta'|^2}\, d^2\theta',$$

which is smooth and bounded, $|\alpha(\theta)| \le C$. The lens map is $\eta(\theta) = \theta - \alpha(\theta)$, its Jacobian is $A(\theta) = D\eta(\theta) = I - \mathrm{Hess}\, \psi(\theta)$, and the images of a source at $\beta$ are the solutions of $\eta(\theta) = \beta$, equivalently the critical points of the Fermat potential $T_\beta(\theta) = \frac{1}{2}|\theta - \beta|^2 - \psi(\theta)$. The source is not on a caustic if $\det A(\theta) \ne 0$ at every image. Images are minima, saddle points or maxima of $T_\beta$ according as $\det A > 0$ and $\mathrm{tr}\, A > 0$, $\det A < 0$, or $\det A > 0$ and $\mathrm{tr}\, A < 0$.

**Theorem (Burke 1981; McKenzie 1985).** Under these hypotheses, for every source position $\beta$ not on a caustic, the number $n$ of images is finite and odd. More precisely, with $n_{\min}$, $n_{\mathrm{sad}}$ and $n_{\max}$ the numbers of minima, saddle points and maxima,

$$n_{\min} - n_{\mathrm{sad}} + n_{\max} = 1, \qquad n = 1 + 2 n_{\mathrm{sad}}.$$

## Depends on

- [Thin-lens magnification](thin-lens-magnification.md)
- [Magnification from convergence and shear](magnification-from-convergence-and-shear.md)

## Proof depends on

- [Thin-lens magnification](thin-lens-magnification.md)

## Expansion

1. Show that the deflection of a smooth, bounded, integrable convergence is smooth and bounded, so that $|\eta(\theta) - \theta| \le C$ for all $\theta$.
2. Deduce that $\eta$ is proper; hence $\eta^{-1}(\beta)$ is compact, and when $\beta$ is a regular value it is discrete, hence finite.
3. Show that $\eta$ is properly homotopic to the identity via $\eta_s(\theta) = \theta - s\,\alpha(\theta)$, $s \in [0, 1]$, so its Brouwer degree is $1$.
4. Compute the degree at a regular value as the sum of $\mathrm{sign}\, \det A$ over images, giving $(n_{\min} + n_{\max}) - n_{\mathrm{sad}} = 1$.
5. Identify the sign of $\det A$ and of $\mathrm{tr}\, A$ at a nondegenerate critical point of $T_\beta$ with its Morse index ($0$, $1$ or $2$), using $\mathrm{Hess}\, T_\beta = A$.
6. Conclude $n = n_{\min} + n_{\mathrm{sad}} + n_{\max} = 1 + 2 n_{\mathrm{sad}}$.

## Sources

- W. L. Burke, *Multiple gravitational imaging by distributed masses*, The Astrophysical Journal **244**, L1 (1981). doi:10.1086/183466. The odd-number theorem for smooth transparent lenses.
- R. H. McKenzie, *A gravitational lens produces an odd number of images*, Journal of Mathematical Physics **26** (7), 1592–1596 (1985). doi:10.1063/1.526923. Rigorous proof by topological methods.
- P. Schneider, J. Ehlers, E. E. Falco, *Gravitational Lenses*, Springer, Astronomy and Astrophysics Library (1992; 1999 printing ISBN 978-3-540-66506-9). Thin-lens theory, lens map, Fermat potential and image classification.
