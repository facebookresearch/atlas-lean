# Huber stress components beneath a parabolic indenter

Consider frictionless normal contact without adhesion between a rigid paraboloid of profile $r^2/(2R)$ and a homogeneous isotropic linearly elastic half-space. Use the small-slope half-space model. Let $R>0$ be the curvature radius at the tip, $a>0$ the contact radius and $E^*>0$ the effective elastic modulus. In cylindrical coordinates $r$ is the distance from the load axis and $z$ is depth measured into the solid. Normal stress is negative in compression.

Define the pressure scale $p_0:=4E^*a/(3\pi R)$.

For $r>0$ and $z>0$ set

$$
u=\frac{r^2+z^2-a^2+\sqrt{(r^2+z^2-a^2)^2+4a^2z^2}}{2}.
$$

Define the two dimensionless Huber profiles $H_{zz}$ and $H_{rz}$ for the vertical normal and radial shear components of traction on a plane with normal in the direction of increasing $z$ by

$$
\begin{aligned}
H_{zz}(r,z)&=-\frac32\left(\frac{z}{\sqrt u}\right)^3
  \frac{a^2u}{u^2+a^2z^2},\\
H_{rz}(r,z)&=-\frac32\frac{rz^2}{u^2+a^2z^2}
  \frac{a^2\sqrt u}{u+a^2}.
\end{aligned}
$$

## Depends on

- [Cauchy traction vector](../linear-elastostatics/cauchy-stress-small-strain-and-mohr-s-circle/traction.md): the component convention for a plane with normal in the direction of increasing $z$.

## Proof depends on

None.

## Remarks

The source's claims beyond the statement above.

For the parabolic contact in §2.5.3, Popov, Heß and Willert give the surface pressure $p(r)=2E^*\sqrt{a^2-r^2}/(\pi R)$ on $0\le r\le a$ and zero outside the disk (§2.2, p. 6, (2.4), and §2.5.3, p. 16, (2.30); see also Fig. 2.11 on p. 17). They identify $p_0$ as the disk average (p. 16, (2.31)). They attribute the interior stress field to Huber (p. 16) and give $\sigma_{zz}=p_0 H_{zz}$ and $\sigma_{rz}=p_0 H_{rz}$ in (2.32)–(2.33), p. 18.

## Sources

- V. L. Popov, M. Heß and E. Willert, [*Handbook of Contact Mechanics: Exact Solutions of Axisymmetric Contact Problems*](https://depositonce.tu-berlin.de/bitstreams/f8b48423-a130-4e72-b9e7-bd89b8d10233/download#page=28), Springer (2019), §2.5.3, pp. 15–18, (2.28)–(2.33), especially [the last two components of (2.32) and the auxiliary variable in (2.33), p. 18](https://depositonce.tu-berlin.de/bitstreams/f8b48423-a130-4e72-b9e7-bd89b8d10233/download#page=31). See §2.2, p. 6, for the half-space assumptions.
