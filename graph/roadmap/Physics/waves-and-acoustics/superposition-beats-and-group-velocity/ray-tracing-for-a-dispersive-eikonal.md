# Ray tracing for a dispersive eikonal in a current

Let $x$ be horizontal position and $t$ time in open real intervals $I$ and $J$. For a real $C^2$ phase $\theta$ on $I\times J$ write $k=\partial_x\theta>0$ for wavenumber and $\omega=-\partial_t\theta$ for angular frequency. Assume the eikonal (Hamilton–Jacobi) equation

$$
\omega(x,t)=\Omega(k(x,t),x,t),
$$

where the real dispersion branch $\Omega(q,x,t)$ is $C^1$ near the graph $q=k(x,t)$.

Let $X$ be a $C^1$ curve in $I$ on an open subinterval of $J$, and put $K(t)=k(X(t),t)$ and $W(t)=\omega(X(t),t)$. If the curve follows the laboratory-frame transport velocity, $\dot X=\Omega_q(K(t),X(t),t)$, its lift satisfies the ray equations

$$
\dot X=\Omega_q,\qquad \dot K=-\Omega_x,\qquad \dot W=\Omega_t.
$$

Dots denote time derivatives. The right sides use $q=K(t)$ and $x=X(t)$ after taking partial derivatives. In momentum–position order, $(\dot K,\dot X)$ is the Hamiltonian vector field of $\Omega$ at $(K,X,t)$. The absolute frequency $W$ is constant along each ray when $\Omega$ has no explicit time dependence.

For the surface gravity wave model, prescribe a fixed depth profile $h\in C^1(I;(0,\infty))$, a current $U\in C^1(I\times J;\mathbb R)$ and gravitational acceleration $g>0$. Use the linear dispersion law

$$
\sigma(q,x)=\sqrt{gq\tanh(qh(x))},\qquad
\Omega(q,x,t)=\sigma(q,x)+qU(x,t)\quad(q>0).
$$

Here $\sigma$ is the intrinsic frequency and $\sigma_q$ the intrinsic group velocity. The laboratory-frame velocity includes the current $U$:

$$
\dot X=\sigma_q+U,\qquad \dot K=-\sigma_x-KU_x,\qquad \dot W=KU_t.
$$

## Depends on

- [Partial derivative along a coordinate axis](../../../Analysis/real-functions/multivariable-calculus/partial-and-directional-derivatives/partial-derivatives-and-symmetry-of-mixed-partia/partial-deriv.md)
- [Group velocity of a narrow-band wave packet](group-velocity-of-a-wave-packet.md)
- [Hamiltonian vector field](../../classical-mechanics/hamiltonian-and-lagrangian-mechanics/hamiltonian-vector-field.md)

## Proof depends on

- [Value and gradient along a first-order characteristic](../../../Analysis/partial-differential-equations/cauchy-kovalevskaya-theorem/characteristic-lifts-of-classical-cauchy-data/value-and-gradient-along-a-first-order-characteristic.md)
- [Mean value theorem for real functions](../../../Analysis/real-functions/differential-calculus/mean-value-and-taylor-theorems/mean-value-theorem.md)

## Related topics

- [Conservation of wave crests and transport of wavenumber](conservation-of-wave-crests.md)
- [Dispersion relation from the linearized free-surface conditions](../../../EarthScience/geophysical-fluid-dynamics/dispersion-of-surface-gravity-waves/dispersion-from-surface-conditions.md)

## Sources

- V. Ivrii, [*Partial Differential Equations*](https://www.math.toronto.edu/ivrii/PDE-textbook/PDE-textbook.pdf#page=52), University of Toronto, snapshot of 7 June 2021, PDF © 2026 (SHA-256 `02c9eb1e43203930108b468adf12dd82142b16475893db2a741856f188010a56`), §2.2.2, (2.2.2), (2.2.5)–(2.2.8) and Remark 2.2.3, (2.2.10)–(2.2.11), pp. 42–44. Use position and time as the two coordinates, with momenta $k,-\omega$; the stated regularity makes the characteristic calculation pointwise.
- T. Halsne, K. H. Christensen, G. Hope and Ø. Breivik, [*Ocean wave tracing v.1: a numerical solver of the wave ray equations for ocean waves on variable currents at arbitrary depths*](https://gmd.copernicus.org/articles/16/6515/2023/), Geoscientific Model Development 16 (2023), §2.1, (2)–(10), pp. 6516–6517 (ray system for $\Omega$ and its specialisation to water waves). Here $h$ replaces $d$, and $K,W$ distinguish values on a ray from fields. The eikonal is a hypothesis, not an assertion about the accuracy of geometrical optics.
