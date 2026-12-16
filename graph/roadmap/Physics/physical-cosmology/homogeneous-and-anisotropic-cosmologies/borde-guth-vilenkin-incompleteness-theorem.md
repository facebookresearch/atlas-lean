# Borde–Guth–Vilenkin past geodesic incompleteness theorem

A spacetime that has been expanding on average along a past-directed geodesic, in a purely kinematic sense and without any energy condition, has that geodesic past incomplete: averaged expansion bounds the past affine length.

Setting: $(M,g)$ is a time-oriented Lorentzian manifold, $c = 1$, with a smooth unit future-directed timelike vector field $u$ (the comoving congruence) on a neighbourhood of the geodesic considered. No field equations or energy conditions are assumed. For a timelike geodesic $\gamma$ with unit tangent $v$ and proper time $\tau$, let $\gamma_{\mathrm{rel}} = -g(u,v) \ge 1$ be the relative Lorentz factor, assume $\gamma_{\mathrm{rel}} > 1$ along $\gamma$, put $F(\gamma) = \tfrac12\ln\frac{\gamma + 1}{\gamma - 1} > 0$ and define the Hubble rate measured along $\gamma$ by

$$
H(\tau) = -\frac{1}{\gamma_{\mathrm{rel}}^2 - 1}\frac{d\gamma_{\mathrm{rel}}}{d\tau} = \frac{d}{d\tau}F\big(\gamma_{\mathrm{rel}}(\tau)\big),
$$

which equals $\dot a/a$ for FLRW with $u$ comoving and agrees with the relative-velocity definition of the source. For a null geodesic with affine parameter $\lambda$, tangent $k$ and energy $E = -g(u,k) > 0$, define $H(\lambda) = \frac{d}{d\lambda}(1/E)$.

**Theorem (Borde–Guth–Vilenkin 2003).** (a) If $\gamma$ is timelike on $[\tau_i,\tau_f]$ and $H_{\mathrm{av}} = \frac{1}{\tau_f - \tau_i}\int_{\tau_i}^{\tau_f}H\, d\tau > 0$, then

$$
\tau_f - \tau_i \le \frac{F\big(\gamma_{\mathrm{rel}}(\tau_f)\big)}{H_{\mathrm{av}}}.
$$

(b) If $\gamma$ is null on $[\lambda_i,\lambda_f]$, normalized by $E(\lambda_f) = 1$, and $H_{\mathrm{av}} = \frac{1}{\lambda_f - \lambda_i}\int_{\lambda_i}^{\lambda_f}H\, d\lambda > 0$, then $\lambda_f - \lambda_i \le 1/H_{\mathrm{av}}$. (c) Consequently, if a past-inextendible geodesic satisfies $H_{\mathrm{av}} \ge H_{\min} > 0$ over every interval ending at the fixed final point, it has finite past affine length: it is past incomplete.

## Depends on

- [Geodesic motion and proper time](../general-relativity-foundations/geodesic-motion-proper-time.md)
- [Lorentzian metric](../../relativity-and-mathematical-physics/lorentzian-geometry-and-causal-structure/lorentzian-metric.md)

## Proof depends on

- [Geodesic motion and proper time](../general-relativity-foundations/geodesic-motion-proper-time.md)

## Expansion

1. Define the comoving congruence, the relative Lorentz factor and the photon energy measured by $u$.
2. Check in flat FLRW, using $p \propto 1/a$ for the peculiar momentum, that $H = \dot a/a$ for both definitions, and relate them to the relative velocity of neighbouring comoving observers.
3. Integrate: $\int_{\tau_i}^{\tau_f}H\, d\tau = F(\gamma_{\mathrm{rel}}(\tau_f)) - F(\gamma_{\mathrm{rel}}(\tau_i)) \le F(\gamma_{\mathrm{rel}}(\tau_f))$ since $F > 0$; similarly $\int H\, d\lambda = 1/E(\lambda_f) - 1/E(\lambda_i) \le 1/E(\lambda_f)$.
4. Divide by the averaged rate to obtain (a) and (b), and pass to the limit along a past-inextendible geodesic for (c).

## Sources

- A. Borde, A. H. Guth and A. Vilenkin, "Inflationary spacetimes are incomplete in past directions", Physical Review Letters 90 (2003), 151301. DOI: 10.1103/PhysRevLett.90.151301. Main argument.
