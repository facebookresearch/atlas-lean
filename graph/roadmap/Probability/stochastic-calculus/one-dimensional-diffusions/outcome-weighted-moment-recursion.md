# Moments of path functionals on the event of fixation

With $X$, $T^*$, $G$ and $A = \int_0^{T^*}g(X_s)\,ds$ as in the moment recursion for additive path functionals, assume that the scale function $S$ is finite at $0$ and at $1$ and that both endpoints are accessible, so that $T^* < \infty$ almost surely (an inaccessible endpoint with infinite scale value makes the ratio below undefined, and needs a separate limit statement); let $u(p) = P_p(X_{T^*} = 1) = (S(p) - S(0))/(S(1) - S(0))$ and $H_n(p) = E_p[A^n;\ X_{T^*} = 1]$. Then $H_0 = u$ and

$$H_n = n\,G(g\,H_{n-1}), \qquad n \ge 1,$$

by the same decomposition of $A^n$ and the Markov property at time $t$, since the event of fixation is determined by the path after $t$ (derivation). Where $u(p) > 0$, the moments conditional on fixation are $E_p[A^n \mid X_{T^*} = 1] = H_n(p)/u(p)$. The recursion is the case $c = 0$, $d = 1$ of the path functionals between prescribed frequencies, with exit at $d$. The process conditioned on its exit point is again a diffusion; for exit at $0$ this is the drift of the [diffusion conditioned on loss](../../../Biology/population-genetics/diffusion-theory/allele-age-and-the-maruyama-effect/diffusion-conditioned-on-loss.md), and the same computation (conditioning on the exit event adds $\sigma^2\partial_x\log h$ to the drift, with $h$ its probability; Zhao, Lascoux, Overall and Waxman 2013, Appendix A) with the exit probability $u$ at $1$ in place of $1 - u$ gives drift $\mu + \sigma^2S'(x)/(S(x) - S(0))$ (derivation: $\sigma^2u'/u$ with $u' = S'/(S(1) - S(0))$); $H_n/u$ are the unconditioned moments of $A$ for this conditioned diffusion. Nagylaki (1974, abstract) treats moments of path integrals for conditioned as well as unconditioned processes.

## Depends on

- [Scale function and exit probabilities for one-dimensional diffusions (process level)](../../../Biology/population-genetics/diffusion-theory/selection-duality-and-general-one-dimensional-di/scale-function-and-exit-probabilities-for-one-di.md)
- [Green function, occupation times and mean exit times of a one-dimensional diffusion](../../../Biology/population-genetics/diffusion-theory/selection-duality-and-general-one-dimensional-di/green-function-occupation-times-and-mean-exit-ti.md)
- [Moment recursion for additive path functionals](kac-maruyama-kimura-moment-recursion.md)
- [Path functionals between prescribed frequencies](functionals-between-prescribed-frequencies.md)
- [A one-dimensional diffusion conditioned on loss](../../../Biology/population-genetics/diffusion-theory/allele-age-and-the-maruyama-effect/diffusion-conditioned-on-loss.md)
- [Sojourn density conditioned on fixation](../../../Biology/population-genetics/diffusion-theory/selection-duality-and-general-one-dimensional-di/conditional-green.md)
- [Neutral conditional mean time to fixation](../../../Biology/population-genetics/diffusion-theory/selection-duality-and-general-one-dimensional-di/neutral-fixation-time.md)
- [Scale function of a one-dimensional diffusion](../../../Biology/population-genetics/diffusion-theory/selection-duality-and-general-one-dimensional-di/scale-function.md)

## Proof depends on

- [The process after a deterministic time is a Markov family](../../../Biology/population-genetics/diffusion-theory/construction-and-markov-properties-of-wright-fisher/strong-markov-wright-fisher-with-selection/is-kernel-markov-family-shift.md)
- [Path law of a Markov family](../../../Biology/population-genetics/diffusion-theory/construction-and-markov-properties-of-wright-fisher/strong-markov-wright-fisher-with-selection/map-restrict-path-eq-comp.md)
- [Accessible endpoints give almost sure exit with finite mean exit time](../../../Biology/population-genetics/diffusion-theory/selection-duality-and-general-one-dimensional-di/finite-accessibility-integrals-at-both-endpoints.md)
- [Normalizing a measure on an event](../../foundations/conditional-expectation-and-conditioning/the-measure-conditioned-on-an-event/normalizing-a-measure-on-an-event.md)
- [Transition density of a diffusion conditioned on fixation](transition-density-conditioned-on-fixation.md)
- [Generator of a diffusion conditioned on fixation](generator-conditioned-on-fixation.md)
- [Occupation times and mean absorption time conditioned on fixation](../../../Biology/population-genetics/diffusion-theory/fixation-and-absorption-in-the-wright-fisher-dif/occupation-times-conditioned-on-fixation.md)
- [Conditional sojourn time of the neutral diffusion](../../../Biology/population-genetics/diffusion-theory/selection-duality-and-general-one-dimensional-di/integral-conditional-green-neutral.md)

## Expansion

1. The decomposition of $A^n$ on the event of fixation and the Markov property at time $t$.
2. The recursion with $H_0 = u$ and bounds as in the unconditioned case.
3. The drift formula without assuming interior transition densities, and the identification of $H_n/u$ with the moments of the conditioned diffusion.

## Sources

- S. Karlin and H. M. Taylor, *A Second Course in Stochastic Processes*, Academic Press, New York (1981), Chapter 15 (the Green's function and the occupation formula).
- S. Zhao, M. Lascoux, A. D. J. Overall and D. Waxman, The characteristic trajectory of a fixing allele: a consequence of fictitious selection that arises from conditioning, Genetics 195 (2013), 993–1006, Appendix A. <https://doi.org/10.1534/genetics.113.156059>
- T. Nagylaki, The moments of stochastic integrals and the distribution of sojourn times, Proc. Natl. Acad. Sci. USA 71 (1974), 746–749, abstract. <https://doi.org/10.1073/pnas.71.3.746>
- R. Durrett, *Probability Models for DNA Sequence Evolution*, 2nd ed., Springer (2008), §7.9, pp. 287–289, the conditioned transition probability, (7.51)–(7.52) and Theorem 7.17, (7.55) (neutral mean fixation time), in the [author's final version](https://sites.math.duke.edu/~rtd/Gbook/PM4DNA_0317.pdf).
