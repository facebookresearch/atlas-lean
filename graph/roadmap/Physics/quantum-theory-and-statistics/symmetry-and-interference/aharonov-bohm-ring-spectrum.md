# Aharonov–Bohm spectrum of a charged particle on a ring

**Theorem.** A particle of charge $q$ confined to a ring of radius $R$ around a flux $\Phi$ has energies $E_n = \frac{\hbar^2}{2mR^2}(n - \alpha)^2$, $n \in \mathbb{Z}$, with $\alpha = q\Phi/(2\pi\hbar)$. Then the spectrum is periodic in $\Phi$ with period $2\pi\hbar/q$ and equals the flux-free spectrum if and only if $\alpha$ is an integer.

Setting. $m, R, \hbar > 0$, $q \neq 0$, $\Phi \in \mathbb{R}$. On $L^2(\mathbb{R}/2\pi\mathbb{Z})$ with angle $\varphi$, let

$$
H_\Phi = \frac{1}{2mR^2}\Big(-i\hbar\, \partial_\varphi - \frac{q\Phi}{2\pi}\Big)^2
$$

with domain the Sobolev space $H^2$ of the circle; this is the restriction of $\frac{1}{2m}(-i\hbar\nabla - qA)^2$ to the ring for $A = \frac{\Phi}{2\pi\rho} e_\varphi$, the exterior potential of the [Aharonov–Bohm phase](aharonov-bohm-phase.md).

1. $H_\Phi$ is self-adjoint, $e_n(\varphi) = e^{in\varphi}/\sqrt{2\pi}$ is an orthonormal eigenbasis, and $H_\Phi e_n = E_n e_n$ with $E_n = \frac{\hbar^2}{2mR^2}(n - \alpha)^2$.
2. Multiplication by $e^{i\varphi}$ is a unitary $U$ with $U^{*} H_{\Phi + 2\pi\hbar/q}\, U = H_\Phi$, so the spectrum depends on $\Phi$ only modulo the flux quantum $2\pi\hbar/q$.
3. The ground-state energy is $\frac{\hbar^2}{2mR^2}\, \mathrm{dist}(\alpha, \mathbb{Z})^2$, and the spectrum of $H_\Phi$ equals that of $H_0$ if and only if $\alpha \in \mathbb{Z}$.
4. On any proper open arc, $H_\Phi$ and $H_0$ are related by the local gauge factor $e^{i\alpha\varphi}$, which extends to a single-valued function on the circle only when $\alpha \in \mathbb{Z}$.

## Depends on

- [Aharonov–Bohm phase as the holonomy of the vector potential](aharonov-bohm-phase.md)

## Proof depends on

- [Aharonov–Bohm phase as the holonomy of the vector potential](aharonov-bohm-phase.md)

## Expansion

Part 1 is diagonalization by Fourier series: $(-i\hbar\partial_\varphi - \hbar\alpha) e_n = \hbar(n - \alpha) e_n$. Part 2: $U^{*}(-i\hbar\partial_\varphi)U = -i\hbar\partial_\varphi + \hbar$, which shifts $\alpha$ by one. Part 3: the minimum of $(n - \alpha)^2$ over $n \in \mathbb{Z}$ is $\mathrm{dist}(\alpha, \mathbb{Z})^2$, which is zero exactly for integer $\alpha$, and the sets $\{(n - \alpha)^2\}$ and $\{n^2\}$ have the same minimum only then. Part 4 is the holonomy of part 1 of the phase page, read in a bound-state problem: a field-free region still detects $\Phi$ modulo $2\pi\hbar/q$. Byers and Yang derived this periodicity for flux through a superconducting ring, where the relevant charge is $2e$ and the observed flux quantum is $h/2e$. The thin-ring restriction of the three-dimensional operator is a modelling step.

## Sources

- N. Byers and C. N. Yang, "Theoretical considerations concerning quantized magnetic flux in superconducting cylinders", Physical Review Letters 7 (1961), 46–49. https://doi.org/10.1103/PhysRevLett.7.46
- Y. Aharonov and D. Bohm, "Significance of electromagnetic potentials in the quantum theory", Physical Review 115 (1959), 485–491. https://doi.org/10.1103/PhysRev.115.485
