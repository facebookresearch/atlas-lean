# The product Wiener law of the observation innovations

Let $\Gamma$ be a countable group. In the product experiment, first draw a binary field $X\in\{0,1\}^\Gamma$ of law $\mu$ and independently draw an IID field of standard Brownian paths $(B_i)_{i\in\Gamma}$. Set $Y_i(t)=tX_i+B_i(t)$ and let $b_i(t,Y(t))$ be the countable observation drift, the posterior mean of $X_i$ given all the observations through time $t$. Define the continuous paths

$$
W_i(t)=Y_i(t)-\int_0^t b_i(s,Y(s))\,ds.
$$

As a random element of $C([0,\infty),\mathbb R)^\Gamma$, $W$ has the product of the standard Wiener laws. This gives joint independence of the innovation paths, not just the Brownian law of each coordinate. No invariance or dependence assumption on $\mu$ is needed in this observation experiment.

## Depends on

- [The Brownian observation experiment](finite-brownian-observation-posterior.md)
- [The countable observation drift](rayleigh-group-observation-drift.md)
- [Multidimensional Brownian motion](../../stochastic-calculus/construction-and-sample-paths-of-brownian-motion/multidimensional-brownian-motion.md)

## Proof depends on

- [Countable observation drift is the posterior mean](rayleigh-group-drift-is-posterior.md)

## Sources

- OpenAI Math, [`GroupFactorProof.lean`, lines 20–40](https://github.com/openai/math/blob/fd4aeeb2ee4fc729c18d98444fed42fd0529eeeb/lean/OAI/Probability/StrongRayleigh/GroupFactorProof.lean#L20-L40), `group_innovation_map_eq`; [`ReferenceInnovationLaw.lean`, lines 218–302](https://github.com/openai/math/blob/fd4aeeb2ee4fc729c18d98444fed42fd0529eeeb/lean/OAI/Probability/StrongRayleigh/ReferenceInnovationLaw.lean#L218-L302), product-law identification from the finite-subtype conditional characteristic estimates.
- [Documented check, 10 October 2026](https://github.com/carlostoledo1891/cert-machine/blob/250a6ce116bcb511254582ec10ee91667dfb8a8c/certs/openai-math-kernel.json#L15641-L15671) of the fixed StronglyRayleighDPP proof, which uses the product law in [`group_factor_of_finite_response`](https://github.com/openai/math/blob/fd4aeeb2ee4fc729c18d98444fed42fd0529eeeb/lean/OAI/Probability/StrongRayleigh/GroupFactorProof.lean#L42-L54).
