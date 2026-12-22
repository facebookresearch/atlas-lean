# Retarded sound from prescribed volume flow at a point

Treat a spherically symmetric emitter as a fixed point at $x=0$. This compact-source approximation assumes that the relevant wavelengths greatly exceed the emitter's diameter. The background gas is quiescent and unbounded, with uniform density $\rho_0>0$ and constant sound speed $c>0$. Use linear adiabatic acoustics away from the emitter, ignoring viscosity and heat transfer.

For $x\in\mathbb R^3\setminus\{0\}$ set $r=|x|$, and let $t\in\mathbb R$ be time. Suppose the spherical velocity potential $\phi(r,t)$ is purely outgoing: $r\phi(r,t)=F(t-r/c)$ for some real $C^2$ profile $F$ on $\mathbb R$. Write $u_r=\partial_r\phi$ for the outward velocity and $p_1=-\rho_0\partial_t\phi$ for the pressure perturbation. Prescribe the volume emitted per unit time by a real $C^2$ function $Q$ on $\mathbb R$:

$$
\lim_{r\downarrow0}4\pi r^2 u_r(r,t)=Q(t).
$$

Then, at retarded time $\tau=t-r/c$, the point model gives

$$
\phi(r,t)=-\frac{Q(\tau)}{4\pi r},\qquad
p_1(r,t)=\frac{\rho_0 Q'(\tau)}{4\pi r},\qquad
u_r(r,t)=\frac{1}{4\pi}\left(\frac{Q(\tau)}{r^2}+\frac{Q'(\tau)}{cr}\right).
$$

## Depends on

- [Incoming and outgoing spherical sound waves](spherical-sound-waves.md): retain only the outward profile.
- [Velocity potential for linear sound in three dimensions](acoustic-velocity-potential.md): the velocity and pressure conventions.
- [Continuous differentiability on a set](../../../Analysis/calculus-in-normed-spaces/smooth-maps/continuous-differentiability-on-a-set.md)

## Proof depends on

- [Chain rule in one variable](../../../Analysis/calculus-in-normed-spaces/frechet-derivatives/chain-rule-holomorphic.md): differentiate the retarded profile.
- [Product rule](../../../Analysis/calculus-in-normed-spaces/frechet-derivatives/derivative-of-a-product-in-a-normed-algebra.md): differentiate $r\phi$.

## Related topics

- [Acoustic monopole and dipole radiation power](../acoustic-helmholtz-and-radiation/acoustic-monopole-and-dipole-radiation-power.md): see the monopole pressure amplitude for harmonic volume flow with time factor $e^{-i\omega t}$, where $\omega>0$ is angular frequency and $i^2=-1$.
- [Helmholtz–Kirchhoff boundary representation](../acoustic-helmholtz-and-radiation/helmholtz-kirchhoff-integral-representation.md): for that harmonic pressure, take the exterior of any sphere of positive radius centred on the source.

## Sources

- H. Lamb, [*Hydrodynamics*](https://archive.org/details/hydrodynamics00lamb), 6th ed. (1932), Dover printing (1945), Art. 285 (4)–(6), p. 489, the velocity formula after (11), and (13)–(14), pp. 490–491. Here $Q$ is the strength in (14), and $\phi$ is the negative of Lamb's potential.
- S. W. Rienstra and A. Hirschberg, [*An Introduction to Acoustics*](https://sjoerdr.win.tue.nl/papers/boek.pdf#page=273), Eindhoven University of Technology, 6 September 2026, §§2.2.2–2.2.3, pp. 15–16, (2.23)–(2.26) and accompanying discussion (point approximation); §9.2, (9.16)–(9.20), pp. 264–265 (potential and pressure with source path identically zero).
- D. Tong, [*Fluid Mechanics*](https://www.damtp.cam.ac.uk/user/tong/fluids/fluids.pdf#page=158), Cambridge lecture notes, PDF dated 10 June 2026, §4.4.4, (4.76), p. 154: Tong's profile called $Q$ corresponds to $\rho_0 Q/c^2$ here.
