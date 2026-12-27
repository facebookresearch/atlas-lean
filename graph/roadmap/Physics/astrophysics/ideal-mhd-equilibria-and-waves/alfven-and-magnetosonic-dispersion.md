# Alfvén and magnetosonic dispersion relations

In the [linear displacement model](uniform-mhd-displacement.md), take the uniform gas at rest with density $\rho>0$, gas pressure $p>0$, magnetic field $B\in\mathbb R^3$, adiabatic exponent $\gamma>1$ and permeability $\mu_0>0$. Write

$$
c_s^2=\gamma p/\rho,\qquad v_A=\frac{B}{\sqrt{\mu_0\rho}},\qquad a^2=|v_A|^2
$$

for the squared sound speed, Alfvén velocity and squared Alfvén speed. Let $k\in\mathbb R^3$ be the wavevector and $\omega\in\mathbb C$ the frequency. Put $K=|k|^2$ and $q=k\cdot v_A$. Use complex bilinear dot products and $i^2=-1$.

**Theorem.** For the prescribed $k,\omega$, these conditions are equivalent:

1. Some nonzero constant $X\in\mathbb C^3$ gives a solution

    $$
    \xi(x,t)=X\exp(i(k\cdot x-\omega t)).
    $$

2. The squared frequency $\omega^2$ equals one of the values

    $$
    w_A=q^2,\qquad
    w_\pm=\frac{K(c_s^2+a^2)\pm\sqrt{K^2(c_s^2+a^2)^2-4Kc_s^2q^2}}{2}.
    $$

Here $w_A$ is the Alfvén branch. For the magnetosonic branches, $w_+$ is fast and $w_-$ slow, with the nonnegative square root. For any nonzero $X$ satisfying $k\cdot X=B\cdot X=0$, the displacement is incompressible ($\nabla\cdot\xi=0$) and solves the model exactly for $\omega^2=w_A$.

The values need not be distinct. For $k,B\ne0$, $q^2=Ka^2\cos^2\theta$ where $\theta\in[0,\pi]$ measures the angle from $k$ to $B$. For parallel propagation the magnetosonic values are $Kc_s^2$ and $Ka^2$; the latter coincides with $w_A$ and admits transverse amplitudes. For perpendicular propagation they are $K(c_s^2+a^2)$ and zero. The formulas include $B=0$ without using an angle. At $k=0$ all three values vanish and every nonzero amplitude works for $\omega=0$.

## Depends on

- [Linear displacement model for uniform ideal MHD](uniform-mhd-displacement.md)

## Proof depends on

- [Eigenvalues as characteristic roots](../../../LinearAlgebra/eigenvalues-and-canonical-forms/characteristic-polynomials-traces-and-newton-identities/characteristic-polynomials-and-the-cayley-hamilt/characteristic-polynomial/has-eigenvalue-iff-is-root-charpoly.md)

## Sources

- G. I. Ogilvie, [*Astrophysical fluid dynamics*](https://www.cambridge.org/core/journals/journal-of-plasma-physics/article/astrophysical-fluid-dynamics/8B7C81A038428F3A4D5B7F27177FB7C0), J. Plasma Phys. 82 (2016), 205820301, p. 14, (3.16)–(3.17); pp. 24–25, (4.36); §5, pp. 29–31, (5.7)–(5.12), (5.15)–(5.22). We express the spectrum of (5.10) as existence of a displacement amplitude, retaining the unnormalised equation at zero wavevector. Equations (5.21)–(5.22) include coincident values.
- T. Van Doorsselaere, N. Magyar, M. V. Sieyra and M. Goossens, [*The magnetohydrodynamic equations in terms of waveframe variables*](https://www.cambridge.org/core/journals/journal-of-plasma-physics/article/magnetohydrodynamic-equations-in-terms-of-waveframe-variables/1BE5B5C90D7C79991BF89ACCEC467760), J. Plasma Phys. 90 (2024), 905900113, §§2.2.1–2.2.2, pp. 8–9, (2.43), (2.48)–(2.49), for the branches. We take zero background velocity; their magnetosonic formula uses unit wavenumber.
