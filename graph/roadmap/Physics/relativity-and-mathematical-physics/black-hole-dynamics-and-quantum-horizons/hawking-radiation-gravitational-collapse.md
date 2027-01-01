# Hawking radiation: thermal particle creation in gravitational collapse

A free massless real scalar field in the spherical collapse to Schwarzschild specified below radiates, at late times, a thermal flux at the Hawking temperature $T_H=\kappa/2\pi$, filtered by the greybody factors of the black hole potential, independently of the details of the collapse, for quasifree Hadamard initial states without late incoming radiation.

Setting: signature $(-,+,+,+)$, units $G=c=\hbar=k_B=1$. Let $(M,g)$ be a globally hyperbolic, spherically symmetric spacetime describing the collapse of a star to a Schwarzschild black hole of mass $M$: the region outside the stellar surface is isometric to part of the Schwarzschild exterior, the stellar surface crosses $r=2M$ at a finite advanced time, and the geometry is static in the past. (The Oppenheimer–Snyder dust collapse has the same kind of exterior, but its interior is not static in the past.) The surface gravity of the resulting horizon is $\kappa=1/(4M)$. Let $\Phi$ be the free massless real scalar field, $\Box_g\Phi=0$, quantized as the algebra of canonical commutation relations on $(M,g)$, and let $\omega_0$ be a quasifree state of Hadamard type without late incoming radiation: the expected number of quanta coming in from past null infinity in a wave packet of fixed shape tends to $0$ as its advanced time tends to $\infty$. A state coinciding with the static vacuum before the collapse is an example. For $\omega>0$ and angular quantum numbers $(\ell,m)$, let $N_{\omega\ell m}(u_0)$ be the number operator of a normalized positive-frequency outgoing wave packet at future null infinity, with frequency concentrated near $\omega$, translated to retarded time $u_0$.

**Theorem (Hawking 1975; Fredenhagen–Haag 1990).** For these normalized packets, in the limit of narrow frequency bands, taken after $u_0\to\infty$,

$$
\lim_{u_0\to\infty}\omega_0\left(N_{\omega\ell m}(u_0)\right)=\frac{\Gamma_{\omega\ell}}{e^{2\pi\omega/\kappa}-1},\qquad T_H=\frac{\kappa}{2\pi}=\frac{1}{8\pi M},
$$

where $\Gamma_{\omega\ell}\in[0,1]$ is the transmission probability (greybody factor) at frequency $\omega$ through the Schwarzschild potential barrier $V_\ell(r)=\left(1-\frac{2M}{r}\right)\left(\frac{\ell(\ell+1)}{r^2}+\frac{2M}{r^3}\right)$. For such states the limit depends, besides $\Gamma_{\omega\ell}$, only on $\kappa$ and on the short-distance (Hadamard) behaviour of the state near the sphere where the stellar surface crosses the Schwarzschild radius, not on the details of the collapse. The Hadamard condition alone does not suffice, since it controls short distances only: a late incoming thermal bath of occupation $N_{\mathrm{in}}$ would add the reflected contribution $(1-\Gamma_{\omega\ell})N_{\mathrm{in}}$. In the theorem the back-reaction of the radiation on the metric is neglected.

## Depends on

- [Schwarzschild metric](../../physical-cosmology/black-holes/schwarzschild-metric.md)
- [Oppenheimer–Snyder dust collapse](../../physical-cosmology/relativistic-stellar-collapse/oppenheimer-snyder-dust-collapse.md)

## Proof depends on

- [Kruskal–Szekeres coordinates](../../physical-cosmology/black-holes/kruskal-szekeres-coordinates.md)
- [Surface gravity of a Killing horizon and the zeroth law](../relativistic-fields-and-black-hole-mechanics/killing-horizon-surface-gravity-zeroth-law.md)

## Expansion

(1) Quantize the free Klein–Gordon field on a globally hyperbolic spacetime: symplectic space of solutions, CCR algebra, quasifree states and the Hadamard condition; (2) trace outgoing null rays backward through the collapsing star and show the exponential relation $v_0-v\simeq C e^{-\kappa u}$ between retarded time $u$ at future null infinity and advanced time $v$ at past null infinity, using Kruskal coordinates near the horizon; (3) trace the late-time outgoing wave packet backward and split it into a part reflected by the potential barrier toward past null infinity, carrying the fraction $1-\Gamma_{\omega\ell}$ of its norm, and a part transmitted toward the horizon, carrying the fraction $\Gamma_{\omega\ell}$; (4) normalize the transmitted part to unit Klein–Gordon norm and compute its Bogoliubov coefficients, obtaining $|\beta|^2=e^{-2\pi\omega/\kappa}|\alpha|^2$ with $|\alpha|^2-|\beta|^2=1$ (for the transmitted part before this normalization the difference is $\Gamma_{\omega\ell}$, which gives the factor $\Gamma_{\omega\ell}$ in the result); (5) prove the Fredenhagen–Haag scaling limit: the late-time expectation of the transmitted part reduces to the scaling limit of the two-point function at the sphere where the star crosses $r=2M$, which is universal for Hadamard states, while the reflected part contributes nothing because the state has no late incoming radiation; (6) solve the scattering problem for $V_\ell$ and assemble the thermal formula.

## Sources

- S. W. Hawking, Particle creation by black holes, Communications in Mathematical Physics 43 (1975), 199–220, doi:10.1007/BF02345020.
- K. Fredenhagen and R. Haag, On the derivation of Hawking radiation associated with the formation of a black hole, Communications in Mathematical Physics 127 (1990), 273–284, doi:10.1007/BF02096757.
