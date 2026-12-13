# A finitely generated idempotent ideal has flat quotient

Let $R$ be a commutative ring with identity. If an ideal $I$ has a finite generating set and satisfies $I^2=I$, then $I$ is pure: the module $R/I$ is flat over $R$. No hypothesis that $R$ is Noetherian is imposed.

## Sources

- The Stacks Project, *Commutative Algebra*, [Tag 00EH](https://stacks.math.columbia.edu/tag/00EH), revision `58aa52616ac4dd2abbe09658e4f090f126371076`, first assertion for an idempotent generator of a finitely generated ideal equal to its square.
- The Stacks Project, *Commutative Algebra*, [Tag 05KK](https://stacks.math.columbia.edu/tag/05KK), revision `58aa52616ac4dd2abbe09658e4f090f126371076`, Lemma 10.108.5, implication (2) to (1) for an ideal with an idempotent generator; the declaration uses finite generation and ideal idempotence as its hypotheses.
- Mathlib, revision `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`: [Ideal.Pure.of_isIdempotentElem](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/RingTheory/Ideal/Pure.lean#L71 "Ideal.Pure.of_isIdempotentElem").
