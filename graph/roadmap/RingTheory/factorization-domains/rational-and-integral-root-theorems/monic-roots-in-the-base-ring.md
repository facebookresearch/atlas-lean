# A fraction-field root of a monic polynomial belongs to the base ring

Let $A$ be a unique factorization domain, let $K$ be its fraction field with structure map $\iota:A\to K$, and let $p\in A[X]$ be monic. If $x\in K$ satisfies $p(x)=0$ with coefficients mapped by $\iota$, then $x\in\iota(A)$. Here belonging to the base ring means that $x$ is the image of some element of $A$; the assertion is not merely that $x$ satisfies a monic equation.

## Sources

- Allen Altman and Steven Kleiman, [*A Term of Commutative Algebra*](https://web.mit.edu/18.705/www/13Ed.pdf), September 1, 2013, proof of Theorem (10.33), p. 65, for a fraction satisfying a monic equation over a unique factorization domain.
- Mathlib, revision `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`: [isInteger_of_is_root_of_monic](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/RingTheory/Polynomial/RationalRoot.lean#L114 "isInteger_of_is_root_of_monic").
