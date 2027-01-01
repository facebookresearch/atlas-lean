# The Alfvén lever arm for angular momentum

Use the [steady axisymmetric wind](wind-velocity.md) with cylindrical radius $r>0$, density $\rho>0$, velocity $u$ and magnetic field $B$. Write $v_p$ for the meridional projection of a vector $v$ and $v_\phi$ for its azimuthal component. Take constant permeability $\mu_0>0$. Assume azimuthal momentum balance with the magnetic force as the sole torque source:

$$
\rho\big((u\cdot\nabla)u\big)_\phi=(J\times B)_\phi,
\qquad J=\frac{\nabla\times B}{\mu_0}.
$$

Consider any magnetic line with $B_p\ne0$ and nonzero mass loading $k$. Let $\omega$ be its angular velocity. Write $A$ for the nonnegative Alfvén number based on poloidal motion:

$$
A^2=\frac{\mu_0\rho\,|u_p|^2}{|B_p|^2}=\frac{\mu_0 k^2}{\rho}.
$$

**Theorem.** The total axial angular momentum transported per unit mass,

$$
\ell=r u_\phi-\frac{r B_\phi}{\mu_0 k},
$$

is constant along the line. If the line contains a point where $A=1$, let $r_A$ be its cylindrical radius. Then

$$
\ell=\omega r_A^2.
$$

This is a necessary relation at any such point of the classical flow. It neither asserts a crossing nor requires $\omega\ne0$.

## Remarks

The source's claims beyond the statement above. Ogilvie (§9.6, p. 54, after (9.30)) describes magnetic braking: a star loses more spin per unit mass ejected when the lever arm extends far beyond the stellar surface. In the equatorial solar model of Weber and Davis (p. 218, (9)–(12); p. 226, §VII), magnetic stress lets the wind remove as much spin as corotation out to $r_A$ would, even though the gas does not rotate rigidly.

## Depends on

- [Mass loading and rotation of a magnetic line](wind-velocity.md)
- [Current and momentum balance in ideal MHD](../ideal-mhd-equilibria-and-waves/ideal-mhd-dynamics.md)

## Proof depends on

- [Magnetic pressure and tension](../ideal-mhd-equilibria-and-waves/magnetic-pressure-and-tension.md)

## Sources

- G. I. Ogilvie, [*Astrophysical fluid dynamics*](https://www.cambridge.org/core/journals/journal-of-plasma-physics/article/astrophysical-fluid-dynamics/8B7C81A038428F3A4D5B7F27177FB7C0), J. Plasma Phys. 82 (2016), 205820301, §§9.5–9.6, pp. 53–54, (9.21)–(9.30) and figure 16. We use both relations in (9.26) where $A=1$, avoiding the quotient in (9.27).
- J. Heyvaerts and C. Norman, [*The Collimation of Magnetized Winds*](https://articles.adsabs.harvard.edu/pdf/1989ApJ...347.1055H), Astrophys. J. 347 (1989), §II, pp. 1056–1057, (3)–(5), (9)–(10). Their $L$, $\alpha$ and $\Omega$ denote $\ell$, $k$ and $\omega$.
- E. J. Weber and L. Davis, Jr., [*The Angular Momentum of the Solar Wind*](https://articles.adsabs.harvard.edu/pdf/1967ApJ...148..217W), Astrophys. J. 148 (1967), p. 217, abstract; §III, pp. 218–219, (9)–(12) and discussion after (17); §VII, p. 226, (35) and preceding paragraph. The solar calculation illustrates braking in the radial equatorial case.
