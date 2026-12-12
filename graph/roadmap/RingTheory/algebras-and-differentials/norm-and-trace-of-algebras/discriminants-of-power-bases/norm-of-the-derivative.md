# The discriminant of a power basis as a signed norm

Let $L/K$ be a finite separable extension of fields and let $u$ generate a power basis $b=(1,u,\ldots,u^{n-1})$, where $n=[L:K]$. Write $f\in K[X]$ for the monic minimal polynomial of $u$. Evaluating its formal derivative at $u$ gives an element of $L$ whose norm determines the discriminant in $K$:

$$\operatorname{disc}_{L/K}(b)=(-1)^{n(n-1)/2}\,\operatorname{N}_{L/K}\!\left(f'(u)\right).$$

## Sources

- J. S. Milne, [*Algebraic Number Theory*](https://www.jmilne.org/math/CourseNotes/ANT.pdf), v3.08 (19 July 2020), Proposition 2.34, p. 37, last equality, in the characteristic-zero setting there. The pinned field formula has no characteristic-zero assumption.
- Mathlib, revision `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`: [Algebra.discr_powerBasis_eq_norm](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/RingTheory/Discriminant.lean#L198 "Algebra.discr_powerBasis_eq_norm").
