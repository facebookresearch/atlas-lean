# Nonzero elements in a reduced local semiring of dimension at most zero

Let $R$ be a commutative semiring that is local and reduced, and whose prime ideals admit no strict inclusion between two distinct primes (Krull dimension at most zero). Then $R$ is nontrivial and each nonzero $x\in R$ has a multiplicative inverse. The conclusion is the field predicate on the existing semiring operations; it does not assert that those hypotheses supply additive inverses in a semiring.

## Sources

- Allen Altman and Steven Kleiman, [*A Term of Commutative Algebra*](https://web.mit.edu/18.705/www/13Ed.pdf), 1 September 2013, solution to Exercise (13.23), pp. 206–207, in the reduced local ring with a single prime in the last implication. The declaration also applies to commutative semirings.
- The Stacks Project, *Commutative Algebra*, [Tag 00EU](https://stacks.math.columbia.edu/tag/00EU), revision `58aa52616ac4dd2abbe09658e4f090f126371076`, the field assertion for localization at a minimal prime of a reduced commutative ring, not a general semiring assertion.
- Mathlib, revision `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`: [Ring.KrullDimLE.isField_of_isReduced](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/RingTheory/KrullDimension/Zero.lean#L172 "Ring.KrullDimLE.isField_of_isReduced").
