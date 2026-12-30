# Local conservation of acoustic energy

Take a gas with uniform equilibrium density $\rho_0>0$, constant equilibrium pressure $p_0>0$, zero mean velocity and adiabatic sound speed $c>0$. Assume uniform, constant entropy and neglect viscosity and heat conduction. Let $\rho_1,p_1,\mathbf u$ be the real density, pressure and velocity perturbations, jointly $C^1$ on $\Omega\times I$ for an open $\Omega\subseteq\mathbb R^3$ and an open time interval $I$. Suppose they satisfy the linear acoustic equations with neither mass injection nor body force:

$$
\partial_t\rho_1=-\rho_0\nabla\cdot\mathbf u,\qquad
\rho_0\partial_t\mathbf u=-\nabla p_1,\qquad p_1=c^2\rho_1.
$$

For every such solution, the quadratic perturbation energy density $E$ and instantaneous flux $\mathbf I$ satisfy the following local identity. Write $K$ for the kinetic term and $W$ for the compressional term:

$$
K=\frac{\rho_0}{2}|\mathbf u|^2,\qquad W=\frac{p_1^2}{2\rho_0 c^2},\qquad
E=K+W,\qquad \mathbf I=p_1\mathbf u,
$$

$$
\partial_t E+\nabla\cdot\mathbf I=0.
$$

Rienstra and Hirschberg reserve the acoustic interpretation of $E$ and $\mathbf I$ for the unsteady potential component associated with density variations. The identity itself does not require irrotational velocity.

## Sources

- S. W. Rienstra and A. Hirschberg, [*An Introduction to Acoustics*](https://sjoerdr.win.tue.nl/papers/boek.pdf#page=38), Eindhoven University of Technology, 6 September 2026, §2.7.1, p. 30 (which perturbations count as acoustic), and §2.7.2, (2.77a)–(2.80c), pp. 30–31 (quadratic identity and flux). The mass and force terms are zero here; $C^1$ makes the pointwise products differentiable.
- H. Lamb, [*Hydrodynamics*](https://archive.org/details/hydrodynamics00lamb), 6th ed. (1932), Dover printing (1945), Art. 280 (1)–(4), pp. 479–480, Art. 285 (2), (4)–(6), p. 489, and Art. 288 (1)–(3), p. 495. Lamb integrates the two quadratic terms for potential flow, using $p_1=\kappa s$ and $\kappa=\rho_0c^2$; the local law above follows the first reference.
