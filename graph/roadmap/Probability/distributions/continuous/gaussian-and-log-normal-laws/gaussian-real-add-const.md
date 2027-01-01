# Adding a constant to a real Gaussian random variable

Let $P$ be a measure on a measurable space $\Omega$, let $m,c\in\mathbb R$ and let $v$ be a nonnegative real number.
Suppose $Y:\Omega\to\mathbb R$ is $P$-almost everywhere measurable and the image of $P$ under $Y$ is $\mathcal N(m,v)$
on the Borel sets of $\mathbb R$.
Then $Y+c$ is $P$-almost everywhere measurable and has law $\mathcal N(m+c,v)$ under $P$.
This includes $v=0$, when the shifted law is the point mass at $m+c$.

## Sources

- The mathlib Community, *mathlib4*, revision `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`, [`ProbabilityTheory.gaussianReal_add_const`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Probability/Distributions/Gaussian/Real.lean#L378-L384), with [the zero-variance convention](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Probability/Distributions/Gaussian/Real.lean#L219-L226) and [the definition of law](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Probability/HasLaw.lean#L33-L41).
