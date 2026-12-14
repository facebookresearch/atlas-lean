# Magnification of a thin gravitational lens from its convergence and shear

For a thin lens with lensing potential $\psi$, the Jacobian of the lens map $\beta = \theta - \nabla\psi(\theta)$ has eigenvalues $1 - \kappa \pm |\gamma|$, so the magnification of an image is $1/((1 - \kappa)^2 - |\gamma|^2)$; in weak lensing it is $1 + 2\kappa$ to first order.

Let $U \subseteq \mathbb R^2$ be open ($\mathbb R^2$ with its Euclidean structure and Lebesgue measure) and let $\psi : \mathbb R^2 \to \mathbb R$ be $C^2$ on $U$, and let the lens map be $\beta(\theta) = \theta - \nabla\psi(\theta)$, sending image-plane angles $\theta$ to source-plane angles. Define the convergence, the shear, the matrix $A$ and $\mu$ by

$$\kappa = \tfrac12(\psi_{11} + \psi_{22}), \qquad \gamma_1 = \tfrac12(\psi_{11} - \psi_{22}), \qquad \gamma_2 = \psi_{12}, \qquad |\gamma| = \sqrt{\gamma_1^2 + \gamma_2^2} ,$$

$$A = \begin{pmatrix} 1 - \kappa - \gamma_1 & -\gamma_2 \\ -\gamma_2 & 1 - \kappa + \gamma_1 \end{pmatrix}, \qquad \mu = \frac{1}{(1 - \kappa)^2 - |\gamma|^2},$$

with $\mu$ taken to be $0$ where the denominator vanishes. At a regular image ($\det A \ne 0$), $\mu$ is the signed magnification; at a critical point ($\det A = 0$) the value $\mu = 0$ is a convention, not a finite magnification. Then, at every point of $U$:

1. $A$ is the Jacobian matrix of $\beta$: its $(i, j)$ entry is $\partial\beta_i/\partial\theta_j$;
2. the characteristic polynomial of $A$ is $\bigl(X - (1 - \kappa - |\gamma|)\bigr)\bigl(X - (1 - \kappa + |\gamma|)\bigr)$, so its eigenvalues are $1 - \kappa - |\gamma|$ and $1 - \kappa + |\gamma|$;
3. $\det A = (1 - \kappa)^2 - |\gamma|^2$, so $\mu = 1/\det A$;
4. at every $\theta_0 \in U$ with $\det A(\theta_0) \ne 0$, $\beta$ is a $C^1$ local diffeomorphism at $\theta_0$, and $\operatorname{area}\big(B(\theta_0, r)\big) / \operatorname{area}\big(\beta(B(\theta_0, r))\big) \to |\mu(\theta_0)|$ as $r \to 0^+$;
5. weak lensing: if $|\kappa| + |\gamma| \le \epsilon < \tfrac12$, then $|\mu - (1 + 2\kappa)| \le 16\epsilon^2$.

## Remarks

The source's claims beyond the statement above.

Narayan and Bartelmann, Section 3.3.2, point 3 after Eq. (64): "The interpretation of a negative µ is that the parity of the image is reversed."

## Sources

- R. Narayan and M. Bartelmann, *Lectures on Gravitational Lensing*, [arXiv:astro-ph/9606001v2](https://arxiv.org/abs/astro-ph/9606001v2), 1997, Section 3.2, Eqs. (51)–(60), which give the Jacobian matrix, its determinant and the signed magnification. The ball-area limit (item 4) and the explicit weak-lensing estimate (item 5) are consequences in this formulation, not statements printed in Eqs. (51)–(60).
