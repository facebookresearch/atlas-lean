# Finite Brownian observations give an exponentially tilted posterior mean

Let $X\in\{0,1\}^\Gamma$ have probability law $\mu$, for a countable set of sites $\Gamma$. Let $(B_j)_{j\in\Gamma}$ be independent standard Brownian motions, independent of $X$, and put $Y_j(s)=sX_j+B_j(s)$. Fix a finite $S\subseteq\Gamma$, a target site $i\in\Gamma$ and $t\ge 0$. The conditional mean of $X_i$ given $(Y_j(s))_{j\in S,\,0\le s\le t}$ equals, almost surely, the mean of coordinate $i$ in the following finite tilted law:

- Use the marginal of $\mu$ on $S\cup\{i\}$.
- At the endpoint vector $y=(Y_j(t))_{j\in S}$, use the field $h_j=y_j-t/2$ for $j\in S$. If $i\notin S$, set $h_i=0$.
- Weight each binary configuration $x$ by $\exp(\sum_{j\in S\cup\{i\}}h_jx_j)$ and normalize.

In particular, the endpoint values suffice for this conditional mean. At $t=0$ the observations are zero and the conditional mean is the original mean. Strong Rayleigh dependence and shift invariance are not required for this identity.

## Depends on

- [Finite exponential tilts](finite-external-field-response.md)
- [Multidimensional Brownian motion](../../stochastic-calculus/construction-and-sample-paths-of-brownian-motion/multidimensional-brownian-motion.md)
- [Conditional expectation given a sigma-field](../../foundations/conditional-expectation/conditional-expectation-given-a-sigma-field/conditional-expectation.md)

## Proof depends on

- [Bayes' formula for a change of measure](../../foundations/conditional-expectation/bayes-formula-for-an-absolutely-continuous-change-of-measure.md)
- [Brownian bridge](../../stochastic-calculus/strong-markov-property-and-reflection-principle/brownian-bridge-barriers/brownian-bridge.md)

## Sources

- OpenAI Math, [`FiniteEndpointPosterior.lean`, lines 217–286](https://github.com/openai/math/blob/fd4aeeb2ee4fc729c18d98444fed42fd0529eeeb/lean/OAI/Probability/StrongRayleigh/FiniteEndpointPosterior.lean#L217-L286), Gaussian endpoint conditioning with the marginal that includes the target; [`BrownianObservationSufficiency.lean`, lines 90–123](https://github.com/openai/math/blob/fd4aeeb2ee4fc729c18d98444fed42fd0529eeeb/lean/OAI/Probability/StrongRayleigh/BrownianObservationSufficiency.lean#L90-L123), sufficiency of the endpoint for these observations.
- [Documented check, 10 October 2026](https://github.com/carlostoledo1891/cert-machine/blob/250a6ce116bcb511254582ec10ee91667dfb8a8c/certs/openai-math-kernel.json#L15641-L15671) of the fixed StronglyRayleighDPP proof, which uses both facts in [`GroupBrownianPosterior.lean`](https://github.com/openai/math/blob/fd4aeeb2ee4fc729c18d98444fed42fd0529eeeb/lean/OAI/Probability/StrongRayleigh/GroupBrownianPosterior.lean#L159-L194).
