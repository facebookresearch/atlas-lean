# Stationary Beta law and shape transition of a confined run-and-tumble particle

A one-dimensional run-and-tumble particle confined by a harmonic potential $U(x) = \frac{1}{2}\kappa x^2$ is trapped inside $[-v/\kappa, v/\kappa]$ with an exact Beta stationary density that transitions from unimodal passive-like to bimodal active boundary accumulation at $\gamma = \kappa$.

Consider the confined one-dimensional run-and-tumble process $\dot{X}_t = -\kappa X_t + v \sigma_t$ with harmonic stiffness $\kappa > 0$, active speed $v > 0$, and dichotomous Poisson velocity $\sigma_t \in \{-1, +1\}$ flipping at rate $\gamma > 0$. Set the turning-point radius $x_e = v / \kappa > 0$. Because the drift satisfies $-\kappa x + v \le 0$ for $x \ge x_e$ and $-\kappa x - v \ge 0$ for $x \le -x_e$, any trajectory enters $[-x_e, x_e]$ and never leaves it once inside.

On $(-x_e, x_e)$, the coupled stationary Fokker–Planck equations $0 = -\partial_x[(-\kappa x \pm v) P_\pm] \mp \gamma(P_+ - P_-)$ with zero total probability flux admit a unique normalized stationary probability density $p_{\mathrm{st}} = P_+ + P_-$, given by the symmetric Beta law

$$
p_{\mathrm{st}}(x) = \frac{\Gamma\bigl(\frac{\gamma}{\kappa} + \frac{1}{2}\bigr)}{\sqrt{\pi}\,x_e\,\Gamma\bigl(\frac{\gamma}{\kappa}\bigr)} \left(1 - \frac{x^2}{x_e^2}\right)^{\frac{\gamma}{\kappa} - 1} \qquad (-x_e < x < x_e),
$$

and zero outside $(-x_e, x_e)$. As the dimensionless persistence ratio $\gamma / \kappa$ crosses $1$, $p_{\mathrm{st}}$ undergoes an active-to-passive shape transition: it is unimodal and vanishes at $\pm x_e$ for $\gamma > \kappa$ (recovering the Boltzmann Gaussian in the diffusive limit $\gamma, v \to \infty$ with $D = v^2/(2\gamma)$ fixed), uniform on $(-x_e, x_e)$ at $\gamma = \kappa$, and U-shaped with integrable power-law divergences at $\pm x_e$ for $0 < \gamma < \kappa$.

## Depends on

- [One-dimensional run-and-tumble (telegrapher) process](one-dimensional-run-and-tumble-process.md)

## Proof depends on

- [One-dimensional run-and-tumble (telegrapher) process](one-dimensional-run-and-tumble-process.md)
- [Kac's telegrapher equation and its diffusive scaling limit](kac-telegrapher-equation-and-diffusive-limit.md)
- [Beta density integrates to one](../../../distributions/continuous/beta-laws-and-order-statistics/beta-distribution/integral-beta-pdfreal.md)

## Sources

- K. Kitahara, W. Horsthemke, and R. Lefever, *Coloured-noise-induced transitions: exact results for external dichotomous Markovian noise*, Phys. Lett. A 70(5–6) (1979), 377–379, [DOI](https://doi.org/10.1016/0375-9601(79)90336-0).
- A. Dhar, A. Kundu, S. N. Majumdar, S. Sabhapandit, and G. Schehr, *Run-and-tumble particle in one-dimensional confining potentials: steady-state, relaxation, and first-passage properties*, Phys. Rev. E 99 (2019), 032132, [APS](https://doi.org/10.1103/PhysRevE.99.032132).
