# Bretherton–Garrett wave-action conservation

Bretherton and Garrett (1968) state that for a slowly varying linear wavetrain in a moving, inhomogeneous medium, wave energy need not be conserved, because energy can be exchanged with the mean flow, but the leading-order wave action (wave energy divided by intrinsic frequency) obeys a local conservation law along group-velocity rays.

Consider a conservative fluid system supporting linear waves on a background flow $\mathbf{U}(\mathbf{X}, T)$ and medium properties varying slowly on space–time scales $(\mathbf{X}, T) = (\delta\mathbf{x}, \delta t)$ with $0 < \delta \ll 1$, derived from a variational principle with phase-averaged Lagrangian density $\mathcal{L}(\omega, \mathbf{k}, a; \mathbf{X}, T)$ for a WKB wavetrain of amplitude $a(\mathbf{X}, T)$ and phase $\theta(\mathbf{X}, T)/\delta$. Define the local wavevector $\mathbf{k} = \nabla_{\mathbf{X}}\theta$, Eulerian frequency $\omega = -\partial_T\theta$, intrinsic frequency $\hat{\omega} = \omega - \mathbf{U} \cdot \mathbf{k} = \Omega(\mathbf{k}; \mathbf{X}, T) \neq 0$, total group velocity $\mathbf{c}_g = \mathbf{U} + \nabla_{\mathbf{k}}\Omega$, and phase-averaged wave energy density $E = \hat{\omega}\,\partial_{\omega}\mathcal{L}$.

Bretherton and Garrett (1968, Sections 2–3, eq. (3.7), pp. 532–540), Whitham (1974, Chapter 11, Section 11.7) and Bühler (2014, Chapter 4, Section 4.4) state that in the WKB asymptotic limit $\delta \to 0$ with $E = O(a^2)$ quadratic in amplitude, the Whitham variational equations imply that at leading order in $\delta$ the wave-action density $\mathcal{A} = E / \hat{\omega} = \partial_\omega \mathcal{L}$ satisfies the local conservation law

$$
\frac{\partial}{\partial T}\!\left(\frac{E}{\hat{\omega}}\right) + \nabla_{\mathbf{X}} \cdot \!\left(\mathbf{c}_g\,\frac{E}{\hat{\omega}}\right) = 0.
$$

In particular, they state that for a compactly supported wavepacket in a smoothly varying background, the total wave action $\int (E/\hat{\omega})\,d\mathbf{X}$ is conserved at leading order, while the total wave energy evolves as $\frac{d}{dT}\int E\,d\mathbf{X} = \int (E/\hat{\omega})(\partial_T + \mathbf{c}_g \cdot \nabla_{\mathbf{X}})\hat{\omega}\,d\mathbf{X}$.

## Depends on

None.

## Proof depends on

None.

## Sources

- F. P. Bretherton and C. J. R. Garrett, *Wavetrains in inhomogeneous moving media*, Proc. R. Soc. Lond. A 302(1471) (1968), 529–554, [DOI:10.1098/rspa.1968.0034](https://doi.org/10.1098/rspa.1968.0034), Sections 2–3, eq. (3.7), pp. 532–540 (not read; unverified).
- G. B. Whitham, *Linear and Nonlinear Waves*, Wiley (1974), [DOI:10.1002/9781118032954](https://doi.org/10.1002/9781118032954), Chapter 11, Section 11.7 (not read; unverified).
- O. Bühler, *Waves and Mean Flows*, 2nd ed., Cambridge University Press (2014), Chapter 4, Section 4.4 (not read; unverified).
