# Idempotent generators of finitely generated ideals

Let $I$ be a finitely generated ideal of a commutative ring $R$ with identity. The equality $I^2=I$ holds if and only if $I=(e)$ for some $e\in R$ satisfying $e^2=e$. The two idempotences concern different multiplications: ideal product for $I$ and the ring product for the generator.

## Sources

- The Stacks Project, *Commutative Algebra*, [Tag 00EH](https://stacks.math.columbia.edu/tag/00EH), revision `58aa52616ac4dd2abbe09658e4f090f126371076`, first assertion, for the existence of an idempotent generator from the square equality; the cited assertion gives the forward direction of the pinned equivalence.
- Mathlib, revision `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`: [Ideal.isIdempotentElem_iff_of_fg](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/RingTheory/Ideal/IdempotentFG.lean#L20 "Ideal.isIdempotentElem_iff_of_fg").
