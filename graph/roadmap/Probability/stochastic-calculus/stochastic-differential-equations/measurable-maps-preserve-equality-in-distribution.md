# Measurable maps preserve equality in distribution

Let $(\Omega_1,\mathcal A_1,\mu_1)$ and $(\Omega_2,\mathcal A_2,\mu_2)$ be measure spaces and
$S,T$ measurable spaces. For $i=1,2$, let $Y_i:\Omega_i\to S$ agree $\mu_i$-almost everywhere
with a measurable map. Suppose that $Y_1$ and $Y_2$ have the same distribution, meaning that
their image measures on $S$ coincide.

For every measurable $u:S\to T$, the functions $u\circ Y_i$ are again almost everywhere
measurable for their respective measures and have the same distribution on $T$.

## Sources

- Mathlib, revision `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`, [ProbabilityTheory.IdentDistrib and ProbabilityTheory.IdentDistrib.comp](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Probability/IdentDistrib.lean#L61-L108).
