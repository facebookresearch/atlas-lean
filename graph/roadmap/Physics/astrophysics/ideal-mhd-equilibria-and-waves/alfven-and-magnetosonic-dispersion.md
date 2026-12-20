# Alfvén and magnetosonic dispersion relations

In the [linear displacement model](uniform-mhd-displacement.md), take the uniform gas at rest with density $\rho>0$, gas pressure $p>0$, magnetic field $B\in\mathbb R^3$, adiabatic exponent $\gamma>1$ and permeability $\mu_0>0$. Write

$$
c_s^2=\gamma p/\rho,\qquad v_A=\frac{B}{\sqrt{\mu_0\rho}},\qquad a^2=|v_A|^2
$$

for the squared sound speed, Alfvén velocity and squared Alfvén speed. Take a real wavevector $k\in\mathbb R^3$, frequency $\omega\in\mathbb C$ and nonzero constant amplitude $X\in\mathbb C^3$. Use complex bilinear dot products and $i^2=-1$.

**Theorem.** Suppose $\xi(x,t)=X\exp(i(k\cdot x-\omega t))$ solves the model. Put $K=|k|^2$ and $q=k\cdot v_A$.

- For a displacement with $k\cdot X=B\cdot X=0$, the Alfvén relation is $\omega^2=q^2$. This polarisation has $\nabla\cdot\xi=0$.
- Otherwise $\omega^2$ is a magnetosonic root:

    $$
    \omega^2=\frac{K(c_s^2+a^2)\ \pm\sqrt{K^2(c_s^2+a^2)^2-4Kc_s^2q^2}}{2}.
    $$

    The plus sign labels the fast branch and the minus sign the slow branch. We take the nonnegative square root.

This is a necessary dispersion relation, not a claim that polarisations are unique. For $k,B\ne0$, $q^2=Ka^2\cos^2\theta$ where $\theta\in[0,\pi]$ measures the angle from $k$ to $B$. For parallel propagation the two magnetosonic values are $Kc_s^2$ and $Ka^2$; for perpendicular propagation they are $K(c_s^2+a^2)$ and zero. The frequency formulas themselves use no angle or division by $K$, including when $k=0$ or $B=0$.

## Depends on

- [Linear displacement model for uniform ideal MHD](uniform-mhd-displacement.md)

## Proof depends on

None.

## Sources

- G. I. Ogilvie, [*Astrophysical fluid dynamics*](https://www.cambridge.org/core/journals/journal-of-plasma-physics/article/astrophysical-fluid-dynamics/8B7C81A038428F3A4D5B7F27177FB7C0), J. Plasma Phys. 82 (2016), 205820301, p. 14, (3.16)–(3.17); pp. 24–25, (4.36); §5, pp. 29–31, (5.9)–(5.12), (5.15)–(5.22). We keep the frequency form (5.10)–(5.11), (5.18), writing the roots without normalising the wavevector.
- T. Van Doorsselaere, N. Magyar, M. V. Sieyra and M. Goossens, [*The magnetohydrodynamic equations in terms of waveframe variables*](https://www.cambridge.org/core/journals/journal-of-plasma-physics/article/magnetohydrodynamic-equations-in-terms-of-waveframe-variables/1BE5B5C90D7C79991BF89ACCEC467760), J. Plasma Phys. 90 (2024), 905900113, §§2.2.1–2.2.2, pp. 8–9, (2.43), (2.48)–(2.49), for the branches. We take zero background velocity; their magnetosonic formula uses unit wavenumber.
