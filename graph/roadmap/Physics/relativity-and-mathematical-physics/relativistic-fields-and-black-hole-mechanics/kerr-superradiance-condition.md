# Superradiance condition for scalar waves on a Kerr black hole

**Theorem.** For a mode $e^{-i\omega t + im\phi}S(\theta)R(r)$ of the wave equation on a subextremal Kerr exterior, ingoing at the horizon, the amplitudes at infinity satisfy $\omega(|A_{\mathrm{in}}|^2 - |A_{\mathrm{out}}|^2) = (\omega - m\Omega_H)|T|^2$, so the reflected wave is amplified exactly when $\omega(\omega - m\Omega_H) < 0$.

Setting. The Kerr metric with $M > 0$ and $|a| < M$ in Boyer–Lindquist coordinates ([Kerr metric in Boyer–Lindquist coordinates](../../physical-cosmology/rotating-black-holes/kerr-metric-boyer-lindquist.md)), units $G = c = 1$, exterior region $r > r_+ = M + \sqrt{M^2 - a^2}$ ([horizons and extremality](../../physical-cosmology/rotating-black-holes/kerr-horizons-and-extremality.md)), $\Delta = r^2 - 2Mr + a^2$, horizon angular velocity $\Omega_H = a/(r_+^2 + a^2)$, and tortoise coordinate $r_*$ with $dr_*/dr = (r^2 + a^2)/\Delta$, a diffeomorphism from $(r_+, \infty)$ onto $\mathbb{R}$. Consider the scalar wave equation $\Box_g \psi = 0$ and a **mode solution**

$$
\psi = e^{-i\omega t + i m \phi}\, S(\theta)\, R(r), \qquad \omega \in \mathbb{R} \setminus \{0\}, \quad m \in \mathbb{Z}, \quad \omega \neq m\Omega_H ,
$$

where $S$ is a nonzero smooth spheroidal harmonic on $S^2$, an eigenfunction of the angular part of the separated equation with real eigenvalue $\lambda$. Then $u(r_*) = (r^2 + a^2)^{1/2} R(r)$ solves an equation $u'' + W(r_*)\, u = 0$ with a real, smooth potential $W$ depending on $(\omega, m, \lambda)$, and $W \to \omega^2$ as $r_* \to +\infty$, $W \to (\omega - m\Omega_H)^2$ as $r_* \to -\infty$. Suppose $u \not\equiv 0$ has the scattering asymptotics

$$
u = T e^{-i(\omega - m\Omega_H) r_*} + o(1) \quad (r_* \to -\infty), \qquad u = A_{\mathrm{in}} e^{-i\omega r_*} + A_{\mathrm{out}} e^{i\omega r_*} + o(1) \quad (r_* \to +\infty),
$$

with the corresponding asymptotics of $u'$; the first condition says the mode is purely ingoing at the future horizon, which is regularity of $\psi$ there in ingoing Kerr coordinates.

1. The Wronskian $u\,\overline{u}' - \overline{u}\,u'$ is constant in $r_*$, and comparing its limits gives

    $$
    \omega \left( |A_{\mathrm{in}}|^2 - |A_{\mathrm{out}}|^2 \right) = (\omega - m\Omega_H)\, |T|^2 .
    $$

2. $T \neq 0$. Hence $|A_{\mathrm{out}}| > |A_{\mathrm{in}}|$ (superradiant amplification) if and only if $\omega(\omega - m\Omega_H) < 0$; for $\omega > 0$ this is $0 < \omega < m\Omega_H$, possible only when $ma > 0$. If $\omega(\omega - m\Omega_H) > 0$ then $|A_{\mathrm{out}}| < |A_{\mathrm{in}}|$.
3. For the Schwarzschild case $a = 0$, $\Omega_H = 0$ and there is no superradiance.

## Depends on

- [Kerr metric in Boyer–Lindquist coordinates](../../physical-cosmology/rotating-black-holes/kerr-metric-boyer-lindquist.md)
- [Horizons and extremality of the Kerr metric](../../physical-cosmology/rotating-black-holes/kerr-horizons-and-extremality.md)

## Proof depends on

- [Kerr metric in Boyer–Lindquist coordinates](../../physical-cosmology/rotating-black-holes/kerr-metric-boyer-lindquist.md)
- [Horizons and extremality of the Kerr metric](../../physical-cosmology/rotating-black-holes/kerr-horizons-and-extremality.md)

## Remarks

The radial equation is $\Delta \frac{d}{dr}\big(\Delta \frac{dR}{dr}\big) + \big(K^2 - \Delta\, \Lambda\big) R = 0$ with $K = (r^2 + a^2)\omega - am$ and a real constant $\Lambda$ determined by the angular eigenvalue $\lambda$, $a\omega$ and $m$; since $K/(r_+^2 + a^2) = \omega - m\Omega_H$ at $r = r_+$, the potential has the stated limits. $\omega$ times the right side of part 1, $\omega(\omega - m\Omega_H)|T|^2$, is, up to a positive factor, the flux of Killing energy $-T_{ab}\xi^b$ into the future horizon, which is negative in the superradiant regime $0 < \omega < m\Omega_H$: the wave extracts rotational energy from the hole, the wave analogue of the [Penrose process](killing-energy-conservation-and-penrose-process.md), and the horizon field $\chi = \partial_t + \Omega_H\partial_\phi$ is that of [frame dragging](../../physical-cosmology/rotating-black-holes/kerr-frame-dragging.md). Superradiance is the obstruction that the [decay estimates on Kerr](../positive-mass-and-black-hole-stability/linear-wave-decay-on-schwarzschild-and-kerr.md) overcome.

## Sources

- Ya. B. Zel'dovich, "Generation of waves by a rotating body", *JETP Letters* 14 (1971), 180–181.
- A. A. Starobinsky, "Amplification of waves during reflection from a rotating 'black hole'", *Soviet Physics JETP* 37 (1973), 28–32.
- S. A. Teukolsky and W. H. Press, "Perturbations of a rotating black hole. III. Interaction of the hole with gravitational and electromagnetic radiation", *The Astrophysical Journal* 193 (1974), 443–461.
- R. Brito, V. Cardoso and P. Pani, *Superradiance*, Lecture Notes in Physics 906, Springer, 2015 (superradiant scattering of scalar waves off Kerr black holes, from the Wronskian of the radial equation).
- R. Penrose, *The Road to Reality: A Complete Guide to the Laws of the Universe*, Jonathan Cape, London, 2004, §30.7 (energy outflow from negative-energy orbits).
