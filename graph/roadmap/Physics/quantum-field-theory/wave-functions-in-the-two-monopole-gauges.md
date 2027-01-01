# Wave functions in the north and south monopole gauges

Let $e,g\in\mathbb R$, $m>0$ and $\hbar>0$. On $X=\mathbb R^3\setminus\{0\}$ take the magnetic field $B=g\hat r/r^2$, where $r$ is the distance from the origin and $\hat r$ the outward radial unit vector; its outward flux through a sphere centred at the origin is $G=4\pi g$. Let $A_N$ and $A_S$ be the [north and south potentials](north-and-south-monopole-potentials.md) with flux $G$, on $X$ without the negative and without the positive $z$-axis. A particle of charge $e$ has the Hamiltonian $(p-eA)^2/(2m)$ with $p=-i\hbar\nabla$, where $(p-eA)^2=\sum_{j=1}^3(-i\hbar\partial_j-eA_j)^2$ is the sum of the squares of the three component operators.

Let $W$ be an open subset of the overlap of the two domains with a smooth azimuth $\varphi\colon W\to\mathbb R$. For $\psi_S\colon W\to\mathbb C$ of class $C^2$ put

$$
\psi_N=\exp\!\left(\frac{2ieg\varphi}{\hbar}\right)\psi_S .
$$

Then on $W$

$$
(p-eA_N)\psi_N=\exp\!\left(\frac{2ieg\varphi}{\hbar}\right)(p-eA_S)\psi_S,\qquad
\frac{(p-eA_N)^2}{2m}\psi_N=\exp\!\left(\frac{2ieg\varphi}{\hbar}\right)\frac{(p-eA_S)^2}{2m}\psi_S .
$$

So $\psi_S\mapsto\psi_N$ is the local gauge change from the south to the north potential.

## Depends on

- [North and south potentials for a magnetic monopole](north-and-south-monopole-potentials.md)
- [Lagrangian and Hamiltonian of a charged particle in an electromagnetic field](../classical-mechanics/hamiltonian-and-lagrangian-mechanics/charged-particle-in-an-electromagnetic-field.md), for the minimal coupling convention

## Proof depends on

- [North and south potentials for a magnetic monopole](north-and-south-monopole-potentials.md), for $A_N-A_S=\nabla(G\varphi/2\pi)$ on $W$
- [Gauge covariance of the Schrödinger equation](../quantum-mechanics/postulates-of-finite-dimensional-quantum-mechani/quantum-dynamics-and-matter/schrodinger-wave-mechanics/gauge-covariance-of-the-schrodinger-equation.md), with the gauge function $2g\varphi$, for the first identity
- [Derivative of a product in a normed algebra](../../Analysis/calculus-in-normed-spaces/frechet-derivatives/derivative-of-a-product-in-a-normed-algebra.md), for the same identity on functions of class $C^1$

## Expansion

First compare the multiplier with the wave function discussion after (1.8) of the cited notes, whose magnetic charge is the total flux. The first identity is the first item of the gauge covariance theorem for time-independent potentials. The components of $(p-eA_S)\psi_S$ are of class $C^1$ only, so the second identity uses the product rule for such functions.

## Sources

- D. Tong, [*Gauge Theory*](https://www.damtp.cam.ac.uk/user/tong/gaugetheory/gt.pdf), University of Cambridge lecture notes (2018), §1.1.2, (1.8) and the following wave function discussion. The notes use the total flux as the magnetic charge.
- T. T. Wu and C. N. Yang, *Concept of nonintegrable phase factors and global formulation of gauge fields*, Physical Review D 12 (1975), [3845–3857](https://doi.org/10.1103/PhysRevD.12.3845) (not read; unverified).
