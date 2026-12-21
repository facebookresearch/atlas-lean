# Mass loading and rotation of a magnetic line

In cylindrical coordinates $(r,\phi,z)$ let $e_\phi$ be the azimuthal unit vector. Write $v_\phi=v\cdot e_\phi$ and $v_p=v-v_\phi e_\phi$ for the azimuthal component and poloidal part of a vector $v$. Work on an open rotationally invariant region in $\mathbb R^3$ with $r>0$. The density $\rho>0$, velocity $u$ and magnetic field $B$ are steady and $C^1$, with scalars and cylindrical components independent of $\phi$.

Assume ideal MHD continuity and induction with solenoidal $B$. Require also that the electric field have no azimuthal component. Thus

$$
\nabla\cdot(\rho u)=0,\qquad \nabla\cdot B=0,\qquad
E=-u\times B,\qquad \nabla\times E=0,\qquad E_\phi=0.
$$

**Theorem.** Wherever $B_p\ne0$, the signed mass loading $k$ and line angular velocity $\omega$ satisfy

$$
\rho u_p=kB_p,\qquad \omega=\frac{u_\phi-kB_\phi/\rho}{r}.
$$

These relations determine $C^1$ functions satisfying

$$
u=\frac{k}{\rho}B+r\omega e_\phi,\qquad
B_p\cdot\nabla k=B_p\cdot\nabla\omega=0.
$$

Thus $k$ and $\omega$ are constant on every magnetic line, meaning a curve $x$ on an interval with $x'=B(x)$ staying in $B_p\ne0$. Zero loading is allowed. No identification of disconnected lines by a common flux label is needed.

## Depends on

- [Continuity, perfect conduction and induction](../ideal-mhd-equilibria-and-waves/ideal-mhd-dynamics.md)

## Proof depends on

- [Ferraro isorotation for the residual circular motion](../ideal-mhd-equilibria-and-waves/ferraro-isorotation.md)

## Sources

- G. I. Ogilvie, [*Astrophysical fluid dynamics*](https://www.cambridge.org/core/journals/journal-of-plasma-physics/article/astrophysical-fluid-dynamics/8B7C81A038428F3A4D5B7F27177FB7C0), J. Plasma Phys. 82 (2016), 205820301, §§9.1–9.3, pp. 50–52, (9.1)–(9.18) and footnote 15. We impose $E_\phi=0$ explicitly rather than infer it from stationarity; the loading is defined only off poloidal nulls.
- J. Heyvaerts and C. Norman, [*The Collimation of Magnetized Winds*](https://articles.adsabs.harvard.edu/pdf/1989ApJ...347.1055H), Astrophys. J. 347 (1989), §II, p. 1056, (1)–(4): their $\alpha$ and $\Omega$ are $k$ and $\omega$ here.
- G. R. J. Lesur, [*Magnetohydrodynamics of protoplanetary discs*](https://www.cambridge.org/core/journals/journal-of-plasma-physics/article/magnetohydrodynamics-of-protoplanetary-discs/0557575DE812AAA9DD8324A5E6F6165A), J. Plasma Phys. 87 (2021), 205870101, §§11.1–11.2, pp. 87–88, (11.9)–(11.12) and the discussion following (11.17), for the azimuthal constraint and the zero-loading case.
