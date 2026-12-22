# One uniform variable realizes a Markov transition

Let $P:X\to Y$ be a Markov kernel from a measurable space to a nonempty standard Borel space. There exists a jointly measurable function $f:X\times[0,1]\to Y$ such that for every $x$, the pushforward of uniform measure on the unit interval by $u\mapsto f(x,u)$ is $P(x)$.

Source: Mathlib, [`ProbabilityTheory.Kernel.exists_measurable_map_eq_unitInterval`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Probability/Kernel/Representation.lean#L110 "ProbabilityTheory.Kernel.exists_measurable_map_eq_unitInterval").
