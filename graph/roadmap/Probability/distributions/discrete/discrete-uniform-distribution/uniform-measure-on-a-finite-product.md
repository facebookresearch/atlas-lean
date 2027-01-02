# Uniform measure on a finite product

Let $I$ be a finite index set and $\Omega$ a finite measurable space in which every singleton is measurable. For each $i\in I$ choose a subset $S_i\subseteq\Omega$.

For a subset $S$ of a finite discrete space, write $U_S$ for the measure that gives mass $1/|S|$ to each point of $S$ and zero elsewhere when $S$ is nonempty. Set $U_{\varnothing}$ equal to the zero measure. Then, as measures on $\Omega^I$,

$$
U_{\prod_{i\in I} S_i}=\bigotimes_{i\in I} U_{S_i}.
$$

If any $S_i$ is empty, both sides are zero. If $I$ is empty, both give mass one to the empty tuple.

## Sources

- Mathlib, [`ProbabilityTheory.uniformOn_pi`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Probability/UniformOn.lean#L220-L230), with the [uniform measure and empty-set convention](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Probability/UniformOn.lean#L52-L65), the [singleton assumption and counting formula](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Probability/UniformOn.lean#L107-L111) and the [empty product measure](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/MeasureTheory/Constructions/Pi.lean#L340-L346).
