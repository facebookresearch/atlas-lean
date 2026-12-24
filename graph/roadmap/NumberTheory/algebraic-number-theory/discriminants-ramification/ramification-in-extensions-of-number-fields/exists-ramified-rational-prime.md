# A ramified rational prime in every number field of degree greater than one

Let $K$ be a number field, and let $A$ be a commutative ring with an injective ring map
$A \to K$ whose image consists exactly of the elements integral over $\mathbb Z$.
If $[K : \mathbb Q] \ne 1$, there is a rational prime $p$ such that $p\mathbb Z$ is not
unramified in $A$: at least one prime ideal of $A$ above $p\mathbb Z$ ramifies over $\mathbb Z$.

## Sources

- J. S. Milne, [*Algebraic Number Theory*](https://www.jmilne.org/math/CourseNotes/ANT.pdf),
  version 3.08 (2020), Theorem 4.9 and its proof, p. 72.
- Mathlib, [`NumberField.exists_not_isUnramifiedIn`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/NumberTheory/NumberField/ExistsRamified.lean#L30 "NumberField.exists_not_isUnramifiedIn") and
  [`Algebra.IsUnramifiedIn`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/RingTheory/Unramified/Locus.lean#L100 "Algebra.IsUnramifiedIn").
