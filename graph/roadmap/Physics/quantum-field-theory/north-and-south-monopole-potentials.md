# North and south potentials for a magnetic monopole

Let $G\in\mathbb R$ be the total outward magnetic flux through a sphere centred at the origin. On $X=\mathbb R^3\setminus\{0\}$ use spherical coordinates with radius $r$, polar angle $\theta$ measured from the positive $z$-axis and azimuth $\varphi$. Write $\hat r$ and $\hat\varphi$ for the radial and azimuthal unit vectors. Remove the negative $z$-axis from $X$ to obtain $U_N$ and the positive $z$-axis to obtain $U_S$.

The monopole field $B=G\hat r/(4\pi r^2)$ has the following vector potentials on the respective patches:

$$
A_N=\frac{G(1-\cos\theta)}{4\pi r\sin\theta}\,\hat\varphi,
\qquad
A_S=-\frac{G(1+\cos\theta)}{4\pi r\sin\theta}\,\hat\varphi.
$$

The formulas apply off the axis, with smooth extension of $A_N$ across the positive half-axis and of $A_S$ across the negative half-axis. Each potential has curl $B$ on its patch. On any open subset of the overlap admitting a smooth choice of azimuth,

$$
A_N-A_S=\nabla\omega,\qquad \omega=\frac{G\varphi}{2\pi}.
$$

## Depends on

- [Lagrangian and Hamiltonian of a charged particle in an electromagnetic field](../classical-mechanics/hamiltonian-and-lagrangian-mechanics/charged-particle-in-an-electromagnetic-field.md), for the vector potential and the sign of the gauge change

## Proof depends on

None.

## Expansion

The missing results are smoothness on each full patch, the curl identity on each patch and the local gauge relation on the overlap.

## Sources

- D. Tong, [*Gauge Theory*](https://www.damtp.cam.ac.uk/user/tong/gaugetheory/gt.pdf), University of Cambridge lecture notes (2018), §1.1, (1.1), and §1.1.2, (1.5)–(1.8) and the discussion of the two axes. Here $G$ denotes the charge written $g$ in the notes.
