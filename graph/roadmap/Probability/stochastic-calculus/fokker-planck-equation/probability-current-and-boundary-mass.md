# Probability current and boundary mass

For a diffusion on $[0, 1]$ with drift $b$ and infinitesimal variance $a$ whose law has an interior density $p(t, x)$ satisfying the forward equation $\partial_tp = \frac12\partial_x^2(ap) - \partial_x(bp)$, define the probability current $J(t, x) = b(x)p(t, x) - \frac12\partial_x(a(x)p(t, x))$. Then the forward equation is the conservation law $\partial_tp = -\partial_xJ$, and integrating over $[c, d] \subset (0, 1)$ gives

$$\frac{d}{dt}\int_c^dp(t, x)\,dx = J(t, c) - J(t, d),$$

so the interior mass changes only through the currents at the ends of the interval. A stationary density with zero current solves $\frac12(a\pi)' = b\pi$, the equilibrium condition of zero flux; Wright's stationary density of the Wright–Fisher diffusion with mutation solves this equation. In the Poisson random field the mutational input enters through the boundary condition $\lim_{x \downarrow 0}xf(x, t) = \theta\rho(t)$ of Evans, Shvets and Slatkin (2007, Section 3), and the stationary Sawyer–Hartl density has the constant current $\theta\sigma/(1 - e^{-2\sigma})$ for $\sigma \ne 0$ and $\theta/2$ for $\sigma = 0$, nonzero if $\theta > 0$, the rate at which input is carried through $(0, 1)$ to fixation.

## Depends on


- [Wright's stationary density solves the zero-flux equation](../../../Biology/population-genetics/diffusion-theory/construction-and-markov-properties-of-wright-fisher/wright-fisher-diffusion/deriv-flux-wright-density.md)
- [Probability current of the Poisson random field density](../../../Biology/population-genetics/diffusion-theory/poisson-random-field-model/current-prf-density.md)
- [Fixation rate of the Poisson random field](../../../Biology/population-genetics/diffusion-theory/poisson-random-field-model/fixation-rate-of-the-poisson-random-field.md)
- [Probability flux of a diffusion](flux.md)

## Expansion

1. Use the probability-flux definition to put the one-dimensional forward equation in conservation form, $\partial_t p=-\partial_xJ$. For each closed subinterval $[c,d]\subset(0,1)$, justify differentiation under the integral and integrate the spatial derivative to obtain the mass balance $J(t,c)-J(t,d)$.
2. For absorbing endpoints, assume the one-sided limits $J(t,0^+)$ and $J(t,1^-)$ exist uniformly on compact time intervals and are continuous in $t$. Prove separately that the fixation atom grows at rate $J(t,1^-)$ and the loss atom at rate $-J(t,0^+)$.
3. Under appropriate boundary hypotheses, prove the characterization of reversible stationary densities by zero current, beyond the linked Wright stationary density example.
4. The influx argument uses the integrated mutation-input density, the absorbing heat-kernel integral, and the Wright–Fisher specialization of the general boundary condition. To complete the derivation, justify the rescaled entrance-law limit and its integration in time, the time-reversal and time-change steps that give the lower-end occupation asymptotic, and the passage from time-homogeneous to time-dependent coefficients and population size. The linked Poisson random field current and fixation-rate pages cover the constant stationary current, nonzero for $\theta>0$, and its fixation interpretation.

## Proof depends on

- [Differentiation under the integral sign](integral-has-deriv-at.md)
- [Density of the integrated mutation input](../one-dimensional-diffusions/mutation-influx-kernel-density.md)
- [Diagonal heat-kernel integral at an absorbing endpoint](../one-dimensional-diffusions/killed-brownian-diagonal-integral.md)
- [Wright–Fisher specialization of the influx normalization](../one-dimensional-diffusions/wright-fisher-influx-normalization.md)

## Sources

- S. N. Evans, Y. Shvets and M. Slatkin, Non-equilibrium theory of the allele frequency spectrum, Theor. Popul. Biol. 71 (2007), 109–119, abstract and Section 3. <https://doi.org/10.1016/j.tpb.2006.06.005>
- S. Zhao, M. Lascoux, A. D. J. Overall and D. Waxman, The characteristic trajectory of a fixing allele: a consequence of fictitious selection that arises from conditioning, Genetics 195 (2013), 993–1006, Appendix C (the probability current). <https://doi.org/10.1534/genetics.113.156059>
