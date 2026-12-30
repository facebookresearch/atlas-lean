# Law of a composition

Let $P$, $\mu$ and $\nu$ be measures on measurable spaces $\Omega$, $S$ and $T$, respectively.
Suppose $X:\Omega\to S$ is $P$-almost everywhere measurable with law $X_{\ast}P=\mu$ and
$f:S\to T$ is $\mu$-almost everywhere measurable with law $f_{\ast}\mu=\nu$.
Then $f\circ X$ is $P$-almost everywhere measurable with law $(f\circ X)_{\ast}P=\nu$.
Here $g_{\ast}\lambda$ denotes the image of a measure $\lambda$ under a map $g$.

## Sources

- The mathlib Community, *mathlib4*, revision `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`, [`ProbabilityTheory.HasLaw.comp`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Probability/HasLaw.lean#L111-L117) and [the definition of law](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Probability/HasLaw.lean#L30-L41).
