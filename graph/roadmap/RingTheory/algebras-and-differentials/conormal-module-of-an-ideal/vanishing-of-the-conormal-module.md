# The conormal module vanishes exactly for an idempotent ideal

Let $R$ be a commutative ring with identity and $I$ any ideal. The conormal module $I/I^2$ consists only of its zero element if and only if $I\cdot I=I$. This idempotence is a condition on the ideal product; the statement does not assume a finite generating set for $I$.

## Sources

- The Stacks Project, *Commutative Algebra*, revision `58aa52616ac4dd2abbe09658e4f090f126371076`, [conormal module for a quotient map](https://github.com/stacks/stacks-project/blob/58aa52616ac4dd2abbe09658e4f090f126371076/algebra.tex#L41004-L41023), for the quotient description of the conormal module.
- Allen Altman and Steven Kleiman, [*A Term of Commutative Algebra*](https://web.mit.edu/18.705/www/13Ed.pdf), 1 September 2013, §(4.6), p. 19, kernel of a quotient map, and Exercise (10.7), p. 61, for the meaning of idempotence of an ideal. The finite-generation hypothesis of that exercise concerns its separate conclusion about a generator.
- Mathlib, revision `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`: [Ideal.cotangent_subsingleton_iff](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/RingTheory/Ideal/Cotangent.lean#L73 "Ideal.cotangent_subsingleton_iff").
