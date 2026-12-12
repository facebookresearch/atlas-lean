# Countable observation drift is the posterior mean

On a countable group $\Gamma$, give the binary field $X$ any law $\mu$, and take independent standard Brownian motions $(B_i)_{i\in\Gamma}$ independent of $X$. Put $Y_i(t)=tX_i+B_i(t)$, write $Y(t)=(Y_j(t))_{j\in\Gamma}$ and let $\mathcal F_t^Y=\sigma(Y_j(s):j\in\Gamma,\ 0\le s\le t)$. Let $b_i(t,y)$ be the pointwise limsup of the finite-observation tilted means along the translated finite exhaustion at site $i$.

For each fixed $t\ge 0$ and each $i\in\Gamma$,

$$
b_i(t,Y(t))=\mathbb E[X_i\mid\mathcal F_t^Y]\quad\text{almost surely}.
$$

The assertion is about the observation filtration, which does not reveal $X$ as additional data. It identifies the pointwise function at observed fields; it does not assert convergence of the defining sequence for every possible input field.

## Depends on

- [The countable observation drift](rayleigh-group-observation-drift.md)
- [The Brownian observation experiment](finite-brownian-observation-posterior.md)
- [Conditional expectation given a sigma-field](../../foundations/conditional-expectation/conditional-expectation-given-a-sigma-field/conditional-expectation.md)

## Proof depends on

- [Finite Brownian observations give an exponentially tilted posterior mean](finite-brownian-observation-posterior.md)
- [Lévy's upward theorem](../../martingales/levy-s-upward-theorem/levy-upward-theorem.md)

## Sources

- OpenAI Math, [`ReferenceGroupPosterior.lean`, lines 17–39](https://github.com/openai/math/blob/fd4aeeb2ee4fc729c18d98444fed42fd0529eeeb/lean/OAI/Probability/StrongRayleigh/ReferenceGroupPosterior.lean#L17-L39), `groupDrift_condExp_history`; [`GroupBrownianPosterior.lean`, lines 159–194](https://github.com/openai/math/blob/fd4aeeb2ee4fc729c18d98444fed42fd0529eeeb/lean/OAI/Probability/StrongRayleigh/GroupBrownianPosterior.lean#L159-L194), the posterior equality for the countable observation field.
- OpenAI Math, [`GroupDriftPosterior.lean`, lines 13–32](https://github.com/openai/math/blob/fd4aeeb2ee4fc729c18d98444fed42fd0529eeeb/lean/OAI/Probability/StrongRayleigh/GroupDriftPosterior.lean#L13-L32), limit of the finite posterior means.
- [Documented check, 10 October 2026](https://github.com/carlostoledo1891/cert-machine/blob/250a6ce116bcb511254582ec10ee91667dfb8a8c/certs/openai-math-kernel.json#L15641-L15671) of the fixed StronglyRayleighDPP proof; the posterior equality is used in the [proof of the innovation law](https://github.com/openai/math/blob/fd4aeeb2ee4fc729c18d98444fed42fd0529eeeb/lean/OAI/Probability/StrongRayleigh/GroupFactorProof.lean#L20-L40).
