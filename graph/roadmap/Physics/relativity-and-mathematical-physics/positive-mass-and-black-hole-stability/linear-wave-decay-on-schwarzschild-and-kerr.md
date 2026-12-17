# Boundedness and decay for linear waves on subextremal Kerr exteriors

Solutions of the linear scalar wave equation $\Box_{g_{M,a}} \psi = 0$ on any subextremal Kerr black-hole exterior ($|a| < M$) remain uniformly bounded and satisfy integrated local energy and inverse-polynomial pointwise decay.

Let $(M_{\mathrm{ext}}, g_{M, a})$ be the domain of outer communications (exterior up to and including the future event horizon $\mathcal{H}^+$) of a subextremal Kerr black hole with mass $M > 0$ and angular momentum parameter $|a| < M$ (including the non-rotating Schwarzschild case $a = 0$). Let $\psi$ be a smooth solution of the scalar wave equation

$$
\Box_{g_{M, a}} \psi = 0
$$

arising from smooth compactly supported (or sufficiently rapidly decaying weighted Sobolev) Cauchy data on a horizon-penetrating spacelike hypersurface $\Sigma_0$.

**Theorem (Dafermos–Rodnianski 2009; Dafermos–Rodnianski–Shlapentokh-Rothman 2016).** For every subextremal pair $(M, a)$ with $|a| < M$:

1. **Uniform energy boundedness:** The nondegenerate future-directed timelike energy of $\psi$ on every translated slice $\Sigma_\tau$ ($\tau \ge 0$) is uniformly bounded by a constant $C(M, a)$ times its initial energy on $\Sigma_0$.
2. **Integrated local energy decay (Morawetz estimate):** A spacetime bulk integral of first derivatives of $\psi$ (degenerating only on trapped null orbits in the photon sphere / trapping region) is controlled by the initial energy.
3. **Quantitative pointwise decay:** For $\tau \ge 1$, $|\psi|$ decays inverse-polynomially along the exterior, including along the event horizon $\mathcal{H}^+$ (with pointwise decay at least $\tau^{-1}$ from weighted initial data).

Key geometric mechanisms are the Dafermos–Rodnianski red-shift vector field near $\mathcal{H}^+$, frequency-localized Morawetz multipliers handling orbiting trapped null geodesics, and Carter separation overcoming superradiance in the Kerr ergoregion ($|a| > 0$).

## Depends on

- [Schwarzschild metric](../../physical-cosmology/black-holes/schwarzschild-metric.md)
- [Photon sphere of a Schwarzschild black hole](../../physical-cosmology/black-holes/photon-sphere-of-a-schwarzschild-black-hole.md)
- [Kerr metric in Boyer–Lindquist coordinates](../../physical-cosmology/rotating-black-holes/kerr-metric-boyer-lindquist.md)
- [Kerr ergoregion and static limit](../../physical-cosmology/rotating-black-holes/kerr-ergoregion.md)

## Proof depends on


- [Kerr metric in Boyer–Lindquist coordinates](../../physical-cosmology/rotating-black-holes/kerr-metric-boyer-lindquist.md)
- [Kerr horizons and extremality](../../physical-cosmology/rotating-black-holes/kerr-horizons-and-extremality.md)
- [Absorption of the Schwarzschild red-shift cross term](schwarzschild-redshift-cross-term.md)
- [Sign of the Schwarzschild Morawetz angular weight](schwarzschild-morawetz-angular-weight.md)
- [Virial identity for the separated radial wave equation](separated-radial-virial-identity.md)
- [Balance law for the separated Kerr horizon-generator current](kerr-corotating-current-balance.md)

## Expansion

1. Construct the local red-shift multiplier $N$ from positive surface gravity $\kappa>0$ on $\mathcal H^+$ and establish its horizon coercivity. The Schwarzschild cross-term bound gives the absorption step once the coefficient inequalities hold.
2. Establish the Schwarzschild Morawetz bulk and boundary estimates, with degeneration at the photon sphere $r=3M$, and the $r^p$-weighted energy hierarchy near future null infinity $\mathcal I^+$. The angular-weight lemma gives only the sign and zero set of one bulk coefficient.
3. Establish Carter separation of $\Box_{g_{M,a}}$ and the Whiting and Shlapentokh-Rothman mode-stability results that exclude growing modes and real-axis resonances for $|a|<M$.
4. Use the separated current identities to construct coercive frequency-localized Morawetz estimates, control the superradiant boundary terms, and combine the frequency estimates to obtain uniform energy boundedness and decay for the full range $|a|<M$.

## Sources

- M. Dafermos and I. Rodnianski, "The red-shift effect and radiation decay on black hole spacetimes", *Communications on Pure and Applied Mathematics* 62 (2009), 859–919. https://doi.org/10.1002/cpa.20281, Theorems 1.1–1.2 (red-shift effect and quantitative decay on Schwarzschild exteriors).
- M. Dafermos, I. Rodnianski and Y. Shlapentokh-Rothman, "Decay for solutions of the wave equation on Kerr exterior spacetimes III: The full subextremal case $|a| < M$", *Annals of Mathematics* 183 (2016), 787–913. https://doi.org/10.4007/annals.2016.183.3.2, Theorem 1.1 (uniform boundedness and integrated local energy decay across the full subextremal range $|a| < M$).
