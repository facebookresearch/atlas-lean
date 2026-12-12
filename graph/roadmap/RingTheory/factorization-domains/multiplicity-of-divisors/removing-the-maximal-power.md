# Removing a maximal divisor power leaves a nondivisible factor

Let $a,b$ lie in a monoid. Suppose some positive power of $a$ does not divide $b$, and let $m$ be the finite multiplicity of $a$ in $b$. Then there exists $c$ in the same monoid such that

$$b=a^m c\qquad\text{and}\qquad a\nmid c.$$

Here $a\mid c$ means that $c=a d$ for some $d$. The assertion is existence of a right-hand factor $c$, not uniqueness; the monoid need not be cancellative.

## Sources

- Ross Paterson, [*Introduction to the $p$-adic numbers*](https://ramifiedprime.github.io/Teaching/BristolpAdics/Notes.pdf), February 2024, §1.1, Definition 1.1, p. 3, for a nonzero integer and an integer prime, where the remaining factor is coprime to that prime. At the generality of the declaration the conclusion is nondivisibility, not coprimality.
- Mathlib, revision `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`: [FiniteMultiplicity.exists_eq_pow_mul_and_not_dvd](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/RingTheory/Multiplicity.lean#L363 "FiniteMultiplicity.exists_eq_pow_mul_and_not_dvd").
