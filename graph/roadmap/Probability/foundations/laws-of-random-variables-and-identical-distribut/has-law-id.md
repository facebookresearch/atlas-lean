# The identity map has the law of its measure

Let $\mathcal X$ be a measurable space and $\mu$ a measure on $\mathcal X$. Then the identity map of $\mathcal X$ has
law $\mu$ under $\mu$: it is $\mu$-almost everywhere measurable, and the image of $\mu$ under it is $\mu$. Here a map
$X : \Omega \to \mathcal X$ has law $\mu$ under a measure $P$ on $\Omega$ when $X$ is $P$-almost everywhere measurable
and the image measure $P \circ X^{-1}$ equals $\mu$.

## Sources

- The mathlib Community, *mathlib4* at revision fc4f59e577feb1a4956671bc04ac18aaaf8cd842: `ProbabilityTheory.HasLaw.id`, https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Probability/HasLaw.lean#L89-L91, with the predicate `ProbabilityTheory.HasLaw` at https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Probability/HasLaw.lean#L33-L41.
