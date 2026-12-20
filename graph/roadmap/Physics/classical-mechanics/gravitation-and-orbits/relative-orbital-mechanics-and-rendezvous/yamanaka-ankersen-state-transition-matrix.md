# Yamanaka–Ankersen singularity-free state-transition matrix for elliptic relative motion

For arbitrary elliptic eccentricity $0 \le e < 1$, the Tschauner–Hempel equations admit a closed-form fundamental matrix $\Psi(\nu)$ built from $\rho = 1 + e\cos\nu$ and the scaled elapsed time $J(t) = k(t - t_0)$, yielding a state-transition matrix free of any singularity at $e = 0$.

Consider the unforced Tschauner–Hempel equations for eccentricity $0 \le e < 1$ with $\rho(\nu) = 1 + e\cos\nu > 0$, $k = \sqrt{\mu / p^3} > 0$, and $s(\nu) = \rho(\nu)\sin\nu$, $c(\nu) = \rho(\nu)\cos\nu$ (so $s'(\nu) = \cos\nu + e\cos(2\nu)$ and $c'(\nu) = -(\sin\nu + e\sin(2\nu))$). Define the dimensionless elapsed-time integral

$$
J(\nu) = \int_{\nu_0}^{\nu} \frac{d\tau}{\rho(\tau)^2} = k\bigl(t(\nu) - t(\nu_0)\bigr).
$$

**Theorem (Yamanaka–Ankersen closed-form fundamental solution).**

1. **Explicit in-plane fundamental basis.** Four linearly independent solutions $(\tilde x(\nu), \tilde y(\nu))$ of the in-plane Tschauner–Hempel equations $\tilde x'' - 2\tilde y' - \frac{3}{\rho}\tilde x = 0$, $\tilde y'' + 2\tilde x' = 0$ for every $0 \le e < 1$ are:

    $$
    \begin{aligned}
    (\tilde x_1, \tilde y_1) &= \bigl(s(\nu),\; c(\nu)\bigl(1 + \rho(\nu)^{-1}\bigr)\bigr), \\
    (\tilde x_2, \tilde y_2) &= \bigl(c(\nu),\; -s(\nu)\bigl(1 + \rho(\nu)^{-1}\bigr)\bigr), \\
    (\tilde x_3, \tilde y_3) &= (0,\; 1), \\
    (\tilde x_4, \tilde y_4) &= \bigl(2 - 3 e s(\nu) J(\nu),\; -3\rho(\nu)^2 J(\nu)\bigr).
    \end{aligned}
    $$

2. **Singularity-free STM and $e = 0$ continuity.** Assembling the $4 \times 4$ in-plane fundamental matrix $\Phi_{\mathrm{in}}(\nu)$ from these four solutions (and $\begin{pmatrix}\cos\nu & \sin\nu \\ -\sin\nu & \cos\nu\end{pmatrix}$ for $(\tilde z, \tilde z')$) yields a $6 \times 6$ fundamental matrix $\Psi(\nu)$ whose determinant $\det\Psi(\nu) = 1 - e^2 > 0$ is constant and strictly positive for all $0 \le e < 1$. Consequently, the state-transition matrix $\Phi_{\mathrm{TH}}(\nu, \nu_0) = \Psi(\nu)\Psi(\nu_0)^{-1}$ is globally well-defined, analytic in $e \in [0, 1)$, avoids the $1/e$ singularity of earlier formulations, and after undoing the $(\rho/p)$-coordinate scaling and $\nu = nt$ time reparameterization reduces smoothly at $e = 0$ to the Clohessy–Wiltshire state-transition matrix.

## Depends on

- [Tschauner–Hempel equations for eccentric relative orbital motion](tschauner-hempel-eccentric-relative-motion-equations.md)
- [Closed-form Clohessy–Wiltshire state-transition matrix](clohessy-wiltshire-state-transition-matrix.md)

## Proof depends on

- [Tschauner–Hempel equations for eccentric relative orbital motion](tschauner-hempel-eccentric-relative-motion-equations.md)

## Background

- [Kepler's equation has a unique solution and gives the time on an elliptic orbit](../../../../Analysis/ordinary-differential-equations/mechanical-and-engineering-models/kepler-s-equation/kepler-s-equation-has-a-unique-solution.md): relates true anomaly nu to elapsed time t - t_0 needed to evaluate J(t)

## Sources

- K. Yamanaka and F. Ankersen, *New state transition matrix for relative motion on an arbitrary elliptical orbit*, Journal of Guidance, Control, and Dynamics 25(1) (2002), 60–66, [doi:10.2514/2.4875](https://doi.org/10.2514/2.4875), Sections II–IV (Singularity-free fundamental matrix and inverse).
- K. T. Alfriend, S. R. Vadali, P. Gurfil, J. P. How, and L. S. Breger, *Spacecraft Formation Flying: Dynamics, Control and Navigation*, Butterworth-Heinemann / Elsevier, 2010, [doi:10.1016/C2009-0-17485-8](https://doi.org/10.1016/C2009-0-17485-8), Section 5.4.2 (Yamanaka–Ankersen STM).
