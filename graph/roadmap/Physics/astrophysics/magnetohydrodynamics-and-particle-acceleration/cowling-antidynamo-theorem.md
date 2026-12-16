# Cowling's antidynamo theorem

No axisymmetric velocity field can maintain an axisymmetric magnetic field against ohmic decay. The poloidal flux function obeys an advection–diffusion equation without source, so it decays, and the toroidal field, whose only source is shearing of the poloidal field, decays with it.

Setting: an electrically conducting fluid filling a bounded axisymmetric region $V$ with smooth boundary, surrounded by an insulator in which the field is potential and $O(|x|^{-3})$ at infinity; constant magnetic diffusivity $\eta>0$; a smooth, bounded, axisymmetric velocity field $u$ with $u\cdot n = 0$ on $\partial V$; a magnetic field $B$ obeying

$$
\frac{\partial B}{\partial t} = \nabla\times(u\times B) + \eta\nabla^2 B, \qquad \nabla\cdot B = 0
$$

in $V$, with $B$ continuous across $\partial V$. Cylindrical coordinates are $(s,\phi,z)$ and axisymmetric means independent of $\phi$.

**Theorem (Cowling 1933).** If $u$ and $B$ are axisymmetric for all $t\ge 0$, then the magnetic energy tends to zero as $t\to\infty$. More precisely, writing $B = \nabla\times(A\,\hat\phi) + B_\phi\hat\phi$ and $\chi = sA$, the flux function satisfies

$$
\frac{\partial\chi}{\partial t} + u_p\cdot\nabla\chi = \eta\left(\nabla^2\chi - \frac{2}{s}\frac{\partial\chi}{\partial s}\right),
$$

where $u_p$ is the poloidal velocity; this equation has no source term, so $\chi \to 0$, and then $B_\phi \to 0$. In particular no axisymmetric field can be steady or growing.

## Depends on

None.

## Proof depends on

None.

## Expansion

1. Decompose axisymmetric divergence-free fields into poloidal and toroidal parts and express the induction equation as coupled equations for $A$ and $B_\phi$.
2. Derive the source-free equation for $\chi = sA$ and note that the toroidal equation contains a source proportional to the poloidal field.
3. Prove decay of $\chi$ by an energy estimate (or a maximum principle) that uses the insulating exterior and the decay of the potential field at infinity.
4. Show that the toroidal field, driven only by the decaying poloidal field and damped by diffusion, also decays.
5. Recover Cowling's original neutral-point argument: at an O-type point of the poloidal field lines the electromotive force $u\times B$ has no azimuthal component to sustain the current.

## Sources

- T. G. Cowling, "The magnetic field of sunspots", Monthly Notices of the Royal Astronomical Society 94 (1933), 39–48, doi:10.1093/mnras/94.1.39. Original antidynamo argument.
- G. Backus, "The axisymmetric self-excited fluid dynamo", The Astrophysical Journal 125 (1957), 500–524. Rigorous decay proof.
- H. K. Moffatt, Magnetic Field Generation in Electrically Conducting Fluids, Cambridge University Press, Cambridge, 1978, ISBN 0-521-21640-0. Chapter on laminar dynamo theory, Cowling's theorem.
