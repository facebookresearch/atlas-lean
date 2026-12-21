# Bernoulli distribution $\mathrm{Ber}(x, y, p)$

Let $X$ be a measurable space, $x, y \in X$ and $p \in [0, 1]$. The Bernoulli distribution $\mathrm{Ber}(x, y, p)$ is the
measure

$$\mathrm{Ber}(x, y, p) = p\,\delta_x + (1 - p)\,\delta_y$$

on $X$, where $\delta_z$ is the Dirac measure at $z$. The points $x$ and $y$ need not be distinct.

## Sources

- [Mathlib, `ProbabilityTheory.bernoulliMeasure`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Probability/Distributions/Bernoulli.lean#L41-L46).
