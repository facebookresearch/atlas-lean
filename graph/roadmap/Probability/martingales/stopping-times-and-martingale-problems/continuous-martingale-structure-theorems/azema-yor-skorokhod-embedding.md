# Azema-Yor solution of the Skorokhod embedding problem

For a centred integrable target law, stopping standard Brownian motion started at zero when its running maximum is first at least the barycenter function of that law, evaluated at the current position, embeds the law. Among the embeddings whose stopped process is uniformly integrable, it maximizes the law of the maximum.

**Theorem (Azéma–Yor embedding).** Let $\mu$ be a probability measure on $\mathbb R$ with $\int|x|\,\mu(dx)<\infty$ and $\int x\,\mu(dx)=0$, and define the barycenter function $\Psi_\mu(x)=\mu([x,\infty))^{-1}\int_{[x,\infty)}y\,\mu(dy)$ for $x$ with $\mu([x,\infty))>0$, and $\Psi_\mu(x)=x$ otherwise. Let $B$ be a standard Brownian motion started at $0$ with running maximum $S_t=\max_{s\le t}B_s$, and let

$$T=\inf\{t\ge0:S_t\ge\Psi_\mu(B_t)\}.$$

Then $T<\infty$ almost surely, $B_T$ has law $\mu$, and the stopped process $(B_{t\wedge T})_{t\ge0}$ is uniformly integrable. Moreover, for every stopping time $\tau$ such that $B_\tau\sim\mu$ and $(B_{t\wedge\tau})$ is uniformly integrable, $\Pr(S_\tau\ge y)\le\Pr(S_T\ge y)$ for all $y\in\mathbb R$.

## Expansion

Introduce the barycenter function and its right-continuous inverse, and verify that S_T and B_T are related through it. Use the family of local martingales F(S_t) - (S_t - B_t) F'(S_t), which follow from Ito's formula for functions of the maximum, and optional stopping to compute the law of S_T. Identify the law of B_T as mu by inverting the barycenter relation. Prove the optimality by a pathwise inequality for the maximum combined with Doob-type martingale bounds.

## Depends on

- [Optional stopping for right-continuous martingales](../optional-stopping-right-continuous.md)
- [Existence of Brownian motion](../../../stochastic-calculus/construction-of-brownian-motion/construction-and-sample-paths-of-brownian-motion/exists-is-brownian-real.md)

## Proof depends on

- [General optional stopping for uniformly integrable martingales](../../optional-stopping-theorem/integral-stopped-value-at-top-eq-of-unif.md)
- [Reflection principle](../../../stochastic-calculus/markov-properties-and-paths-of-brownian-motion/strong-markov-property-and-reflection-principle/reflection-principle.md)

## Sources

- J. Azema and M. Yor, Une solution simple au probleme de Skorokhod, Seminaire de Probabilites XIII, Lecture Notes in Mathematics 721, Springer (1979), 90-115, <https://doi.org/10.1007/BFb0070852>.
- D. Revuz and M. Yor, Continuous Martingales and Brownian Motion, 3rd ed., Springer (1999), Chapter VI, Section 5, <https://doi.org/10.1007/978-3-662-06400-9>.
