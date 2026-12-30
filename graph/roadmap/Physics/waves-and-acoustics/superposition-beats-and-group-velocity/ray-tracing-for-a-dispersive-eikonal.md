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

Dots denote time derivatives. The right sides use $q=K(t)$ and $x=X(t)$ after taking partial derivatives. In momentum–position order, $(\dot K,\dot X)$ is the Hamiltonian vector field of $\Omega$ at $(K,X,t)$. The absolute frequency $W$ is constant along each ray when $\Omega(q,x,t)=\Omega(q,x,s)$ for all real $q$, all $x\in I$ and all $t,s\in J$.

## Proof sketch

On a branch without explicit time dependence, $\dot W = \Omega_t = 0$ on the ray's open time interval, and a function with zero derivative on an open interval is constant (a consequence of the mean value theorem), so $W$ is constant along the ray.

## Related topics

- [Conservation of wave crests and transport of wavenumber](conservation-of-wave-crests.md)
- [Dispersion relation from the linearized free-surface conditions](../../../EarthScience/geophysical-fluid-dynamics/dispersion-of-surface-gravity-waves/dispersion-from-surface-conditions.md)

## Sources

- V. Ivrii, [*Partial Differential Equations*](https://www.math.toronto.edu/ivrii/PDE-textbook/PDE-textbook.pdf#page=52), University of Toronto, snapshot of 7 June 2021, PDF © 2026 (SHA-256 `02c9eb1e43203930108b468adf12dd82142b16475893db2a741856f188010a56`), §2.2.2, (2.2.2), (2.2.5)–(2.2.8) and Remark 2.2.3, (2.2.10)–(2.2.11), pp. 42–44. Use position and time as the two coordinates, with momenta $k,-\omega$; the stated regularity makes the characteristic calculation pointwise.
- T. Halsne, K. H. Christensen, G. Hope and Ø. Breivik, [*Ocean wave tracing v.1: a numerical solver of the wave ray equations for ocean waves on variable currents at arbitrary depths*](https://gmd.copernicus.org/articles/16/6515/2023/), Geoscientific Model Development 16 (2023), §2.1, (2)–(10), pp. 6516–6517 (ray system for $\Omega$ and its specialisation to water waves). Here $K,W$ distinguish values on a ray from fields. The eikonal is a hypothesis, not an assertion about the accuracy of geometrical optics.
