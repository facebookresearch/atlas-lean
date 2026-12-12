# A uniform nilpotence exponent on a finitely generated module

Let $R$ be a commutative semiring with identity and let $M$ be a finitely generated $R$-module whose addition makes it a commutative monoid. For an $R$-linear endomorphism $f$ of $M$, the following are equivalent:

- There is a natural number $N$ such that $f^N$ is the zero endomorphism of $M$.
- For each $x\in M$ there is a natural number $n$, possibly depending on $x$, such that $f^n(x)=0$.

Here powers mean iterated composition. Finite generation is required, but a basis for $M$ is not.

## Sources

- Sheldon Axler, [*Linear Algebra Done Right*](https://linear.axler.net/LADR4e.pdf), fourth edition, PDF of 26 November 2026, §8A, Definition 8.14 and the sentence following it, p. 303, for operators on nonzero finite-dimensional real or complex vector spaces (standing assumptions on p. 297).
- Mathlib, revision `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`: [Module.End.isNilpotent_iff_of_finite](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/RingTheory/Finiteness/Nilpotent.lean#L21 "Module.End.isNilpotent_iff_of_finite").
