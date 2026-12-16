# Schneider's minimum magnification theorem

A thin gravitational lens with non-negative surface mass density always produces at least one image of a source that is magnified, not demagnified, relative to the same source seen without the lens. That image is the one at the global minimum of the Fermat potential, which is the first image to arrive.

Setting: Use the thin-lens setting of Burke's odd-number theorem: dimensionless angular coordinates, smooth bounded integrable convergence $\kappa \ge 0$, lens potential $\psi$ with $\nabla^2 \psi = 2\kappa$ and bounded deflection $\alpha = \nabla\psi$, Fermat potential $T_\beta(\theta) = \frac{1}{2}|\theta - \beta|^2 - \psi(\theta)$, and Jacobian $A = I - \mathrm{Hess}\, \psi$. Write

$$A = \begin{pmatrix} 1 - \kappa - \gamma_1 & -\gamma_2 \\ -\gamma_2 & 1 - \kappa + \gamma_1 \end{pmatrix}, \qquad |\gamma| = \sqrt{\gamma_1^2 + \gamma_2^2},$$

so that the eigenvalues of $A$ are $1 - \kappa \pm |\gamma|$ and the magnification of an image at $\theta$ is $\mu(\theta) = 1/\det A(\theta) = 1/\left((1 - \kappa)^2 - |\gamma|^2\right)$, measured relative to the unlensed source at the same angular-diameter distances.

**Theorem (Schneider 1984).** Under these hypotheses, for every source position $\beta$ the Fermat potential $T_\beta$ attains a global minimum, which is an image. Every image $\theta_0$ that is a local minimum of $T_\beta$ with $\det A(\theta_0) \ne 0$ satisfies

$$0 \le \kappa(\theta_0) < 1, \qquad \mu(\theta_0) \ge \frac{1}{\left(1 - \kappa(\theta_0)\right)^2} \ge 1,$$

with $\mu(\theta_0) = 1$ only if $\kappa(\theta_0) = 0$ and $\gamma(\theta_0) = 0$. In particular, every source not on a caustic has at least one image with magnification $\mu \ge 1$.

## Depends on

- [Thin-lens magnification](thin-lens-magnification.md)
- [Magnification from convergence and shear](magnification-from-convergence-and-shear.md)
- [Burke's odd-number theorem](burke-odd-number-theorem.md)

## Proof depends on

- [Magnification from convergence and shear](magnification-from-convergence-and-shear.md)

## Expansion

1. From the boundedness of $\alpha$, show $\psi(\theta) \le \psi(0) + C|\theta|$, hence $T_\beta(\theta) \to +\infty$ as $|\theta| \to \infty$ and $T_\beta$ attains a global minimum; at a minimum $\nabla T_\beta = 0$, which is the lens equation.
2. At a local minimum $\mathrm{Hess}\, T_\beta = A$ is positive semidefinite, and positive definite when $\det A \ne 0$, so both eigenvalues $1 - \kappa \pm |\gamma|$ are positive.
3. Deduce $|\gamma| < 1 - \kappa$, and with $\kappa \ge 0$ obtain $0 \le \kappa < 1$.
4. Bound $0 < \det A = (1 - \kappa)^2 - |\gamma|^2 \le (1 - \kappa)^2 \le 1$ and invert to get the magnification bound and its equality case.
5. Discuss the reference configuration: the magnification compares with the unlensed source at the same angular-diameter distances, which is what makes the result compatible with photon-number conservation.

## Sources

- P. Schneider, *The amplification caused by gravitational bending of light*, Astronomy and Astrophysics **140**, 119 (1984). The theorem that a lens with arbitrary non-negative mass distribution always produces at least one image with magnification greater than one, and the discussion of the unlensed reference.
- P. Schneider, J. Ehlers, E. E. Falco, *Gravitational Lenses*, Springer, Astronomy and Astrophysics Library (1992; 1999 printing ISBN 978-3-540-66506-9). Thin-lens magnification, image classification by the Fermat potential, and magnification theorems.
