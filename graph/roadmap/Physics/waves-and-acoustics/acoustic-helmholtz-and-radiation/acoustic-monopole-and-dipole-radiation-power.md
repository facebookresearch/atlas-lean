# Acoustic monopole and dipole radiation power

In a uniform fluid $(\rho_0, c_0)$ at angular frequency $\omega > 0$, a harmonic point volume-velocity monopole $Q$ radiates power $P_{\mathrm{mono}} = \frac{\rho_0\omega^2|Q|^2}{8\pi c_0}$, while a point oscillating force dipole $\mathbf{F}$ radiates $P_{\mathrm{dip}} = \frac{\omega^2|\mathbf{F}|^2}{24\pi\rho_0 c_0^3}$.

**Theorem.** Consider time-harmonic acoustic radiation ($e^{-i\omega t}$) at angular frequency $\omega > 0$ and wavenumber $k = \omega/c_0 > 0$ into unbounded three-dimensional quiescent fluid of density $\rho_0 > 0$ and sound speed $c_0 > 0$.

**1. Acoustic monopole (volume-velocity source).** For a point mass-injection rate $\hat q_m(\mathbf{x}) = \rho_0 Q\,\delta(\mathbf{x})$ with complex volume-velocity amplitude $Q \in \mathbb{C}$, the radiating solution of $(\Delta + k^2)p = i\omega\rho_0 Q\,\delta(\mathbf{x})$ is

$$
p_{\mathrm{mono}}(\mathbf{x}) = -i\omega\rho_0 Q\,\frac{e^{ikr}}{4\pi r}, \qquad r = |\mathbf{x}| > 0.
$$

Its time-averaged radiated acoustic power across any sphere $r > 0$ is

$$
P_{\mathrm{mono}} = \frac{\rho_0\omega^2 |Q|^2}{8\pi c_0} = \frac{\rho_0 c_0 k^2 |Q|^2}{8\pi}.
$$

**2. Acoustic dipole (oscillating point force).** For a point force density $\hat{\mathbf{f}}_v(\mathbf{x}) = \mathbf{F}\,\delta(\mathbf{x})$ with constant complex force vector $\mathbf{F} = F\hat{\mathbf{z}}$ ($F \in \mathbb{C}$), the radiating solution of $(\Delta + k^2)p = \nabla\cdot(\mathbf{F}\,\delta(\mathbf{x}))$ is

$$
p_{\mathrm{dip}}(\mathbf{x}) = -\mathbf{F}\cdot\nabla_{\mathbf{x}} G_k(\mathbf{x}, \mathbf{0}) = -\frac{F\cos\theta}{4\pi r^2}(ikr - 1)e^{ikr},
$$

where $\theta$ is the polar angle from $\hat{\mathbf{z}}$. Integrating the far-field radial intensity $I_r = \frac{k^2|F|^2\cos^2\theta}{32\pi^2\rho_0 c_0 r^2} + O(r^{-3})$ over the sphere gives the exact time-averaged radiated power

$$
P_{\mathrm{dip}} = \frac{\omega^2 |\mathbf{F}|^2}{24\pi\rho_0 c_0^3} = \frac{k^2 |\mathbf{F}|^2}{24\pi\rho_0 c_0}.
$$

Equivalently, for two opposite monopoles $\pm Q$ separated by $d \ll k^{-1}$ (dipole strength $D = Qd$, effective force $|F| = \rho_0\omega|D|$), $P_{\mathrm{dip}} = \frac{1}{3}(kd)^2 P_{\mathrm{mono}}$, exhibiting $(kd)^2$ low-frequency cancellation.

## Context

Quantitative multipole hierarchy of aeroacoustics and underwater acoustics, explaining why compact pulsating sources ($\propto k^2$) radiate far more efficiently than oscillating rigid bodies ($\propto k^4$) at low Helmholtz number $ka \ll 1$.

## Depends on

- [Linearized acoustic wave equation, Helmholtz equation and characteristic impedance](linearized-acoustic-helmholtz-equation.md)
- [Outgoing three-dimensional Helmholtz Green's function and Sommerfeld radiation condition](outgoing-helmholtz-greens-function-and-sommerfeld-condition.md)

## Proof depends on

- [Linearized acoustic wave equation, Helmholtz equation and characteristic impedance](linearized-acoustic-helmholtz-equation.md)
- [Outgoing three-dimensional Helmholtz Green's function and Sommerfeld radiation condition](outgoing-helmholtz-greens-function-and-sommerfeld-condition.md)

## Expansion

Convolve the source terms $-i\omega\rho_0 Q\delta$ and $-\nabla\cdot(\mathbf{F}\delta)$ with $G_k$ to obtain $p_{\mathrm{mono}}$ and $p_{\mathrm{dip}}$. Compute the radial velocity $\hat u_r = (i\omega\rho_0)^{-1}\partial_r p$ and time-averaged radial intensity $I_r = \frac{1}{2}\operatorname{Re}(p\overline{\hat u_r})$: for the monopole $I_r = \frac{\rho_0\omega^2|Q|^2}{32\pi^2 c_0 r^2}$, whose integral over $4\pi r^2$ is $P_{\mathrm{mono}}$; for the dipole, the near-field term is purely reactive (out of phase with $p$) and the far-field term integrates over $\int_0^\pi \cos^2\theta\,2\pi\sin\theta\,d\theta = 4\pi/3$ to give $P_{\mathrm{dip}}$.

## Sources

- A. D. Pierce, *Acoustics: An Introduction to Its Physical Principles and Applications*, 3rd ed. (Springer, 2019), Sections 4-3 and 4-4, [doi.org](https://doi.org/10.1007/978-3-030-11214-1).
- L. D. Landau and E. M. Lifshitz, *Fluid Mechanics*, 2nd ed. (Pergamon Press, 1987), Section 74, pp. 282–288.
