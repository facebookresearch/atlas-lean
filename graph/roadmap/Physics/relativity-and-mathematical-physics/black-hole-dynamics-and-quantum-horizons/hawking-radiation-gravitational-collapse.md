# Hawking radiation: thermal particle creation in gravitational collapse

A quantum field in a spacetime describing gravitational collapse to a black hole radiates, at late times, a thermal flux at the Hawking temperature $T_H=\kappa/2\pi$, filtered by the greybody factors of the black hole potential, independently of the details of the collapse and of the initial state.

Setting: signature $(-,+,+,+)$, units $G=c=\hbar=k_B=1$. Let $(M,g)$ be a globally hyperbolic, spherically symmetric spacetime describing the collapse of a star to a Schwarzschild black hole of mass $M$: the region outside the stellar surface is isometric to part of the Schwarzschild exterior, the stellar surface crosses $r=2M$ at a finite advanced time, and the geometry is static in the past (as in Oppenheimer–Snyder collapse). The surface gravity of the resulting horizon is $\kappa=1/(4M)$. Let $\Phi$ be the free massless real scalar field, $\Box_g\Phi=0$, quantized as the algebra of canonical commutation relations on $(M,g)$, and let $\omega_0$ be a quasifree state of Hadamard type, for instance a state coinciding with the static vacuum before the collapse. For $\omega>0$ and angular quantum numbers $(\ell,m)$, let $N_{\omega\ell m}(u_0)$ be the number operator of a positive-frequency outgoing wave packet at future null infinity, with frequency concentrated near $\omega$, translated to retarded time $u_0$.

**Theorem (Hawking 1975; Fredenhagen–Haag 1990).** In the limit of narrow frequency bands,

$$
\lim_{u_0\to\infty}\omega_0\left(N_{\omega\ell m}(u_0)\right)=\frac{\Gamma_{\omega\ell}}{e^{2\pi\omega/\kappa}-1},\qquad T_H=\frac{\kappa}{2\pi}=\frac{1}{8\pi M},
$$

where $\Gamma_{\omega\ell}\in[0,1]$ is the transmission probability (greybody factor) at frequency $\omega$ through the Schwarzschild potential barrier $V_\ell(r)=\left(1-\frac{2M}{r}\right)\left(\frac{\ell(\ell+1)}{r^2}+\frac{2M}{r^3}\right)$. The limit depends only on $\kappa$ and on the short-distance (Hadamard) behaviour of the state near the sphere where the stellar surface crosses the Schwarzschild radius, not on the details of the collapse; the back-reaction of the radiation on the metric is neglected.

## Depends on

- [Schwarzschild metric](../../physical-cosmology/black-holes/schwarzschild-metric.md)
- [Oppenheimer–Snyder dust collapse](../../physical-cosmology/relativistic-stellar-collapse/oppenheimer-snyder-dust-collapse.md)

## Proof depends on

- [Kruskal–Szekeres coordinates](../../physical-cosmology/black-holes/kruskal-szekeres-coordinates.md)
- [Bardeen–Carter–Hawking zeroth law of black hole mechanics](../black-hole-uniqueness-and-mechanics/zeroth-law-of-black-hole-mechanics.md)

## Expansion

(1) Quantize the free Klein–Gordon field on a globally hyperbolic spacetime: symplectic space of solutions, CCR algebra, quasifree states and the Hadamard condition; (2) trace outgoing null rays backward through the collapsing star and show the exponential relation $v_0-v\simeq C e^{-\kappa u}$ between retarded time $u$ at future null infinity and advanced time $v$ at past null infinity, using Kruskal coordinates near the horizon; (3) trace the late-time outgoing wave packet backward and split it into a part reflected by the potential barrier toward past null infinity, carrying the fraction $1-\Gamma_{\omega\ell}$ of its norm, and a part transmitted toward the horizon, carrying the fraction $\Gamma_{\omega\ell}$; (4) compute the Bogoliubov coefficients of the transmitted part, obtaining $|\beta|^2=e^{-2\pi\omega/\kappa}|\alpha|^2$ with $|\alpha|^2-|\beta|^2=1$; (5) prove the Fredenhagen–Haag scaling limit: the late-time expectation reduces to the scaling limit of the two-point function at the sphere where the star crosses $r=2M$, which is universal for Hadamard states; (6) solve the scattering problem for $V_\ell$ and assemble the thermal formula.

## Sources

- S. W. Hawking, Particle creation by black holes, Communications in Mathematical Physics 43 (1975), 199–220, doi:10.1007/BF02345020.
- K. Fredenhagen and R. Haag, On the derivation of Hawking radiation associated with the formation of a black hole, Communications in Mathematical Physics 127 (1990), 273–284, doi:10.1007/BF02096757.
