# Product measure for an arbitrary family of probability spaces

Let $I$ be any index set and let $\mu_i$ be a measure on a measurable space $\Omega_i$ for each $i \in I$.
Equip $\Omega = \prod_{i \in I} \Omega_i$ with the product σ-algebra.

When every $\mu_i$ is a probability measure, the product $P = \bigotimes_{i \in I} \mu_i$ is the probability
measure on $\Omega$ specified by the following cylinder probabilities. For every finite $J \subseteq I$ and
every measurable $B \subseteq \prod_{j \in J} \Omega_j$,

$$
P\{\omega \in \Omega : (\omega_j)_{j \in J} \in B\}
= \left(\bigotimes_{j \in J} \mu_j\right)(B),
$$

where the right side uses the finite product measure. The empty product is the unit mass on the singleton
consisting of the empty tuple.

If any $\mu_i$ is not a probability measure, this construction gives the zero measure on $\Omega$ by convention.

## Sources

- Mathlib, [`MeasureTheory.Measure.infinitePi` and its probability measure instance](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Probability/ProductMeasure.lean#L347-L380), with the [cylinder formula](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Probability/ProductMeasure.lean#L511-L513) and [uniqueness of the projective limit](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/MeasureTheory/Constructions/Projective.lean#L148-L156).
