# Non-Dirac Gaussian measures vanish on singletons

Let $E$ be a complete real normed space with a countable base for its topology, equipped with the Borel $\sigma$-algebra. Let $\mu$ be a Gaussian measure on $E$: its image under every continuous real linear functional is a real Gaussian law, allowing zero variance.

If $\mu\ne\delta_x$ for every $x\in E$, where $\delta_x$ is the unit point mass at $x$, then

$$
\mu(\{y\})=0\qquad\text{for every }y\in E.
$$

## Sources

- Mathlib, [`ProbabilityTheory.IsGaussian.nullSingletonClass`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Probability/Distributions/Gaussian/Fernique.lean#L223-L237) in `Mathlib.Probability.Distributions.Gaussian.Fernique`. The Gaussian hypothesis is [`ProbabilityTheory.IsGaussian`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Probability/Distributions/Gaussian/Basic.lean#L44-L46).
