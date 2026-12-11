# The norm of a power-basis generator from the constant coefficient

Let $R$ be a commutative ring with identity and $S$ a unital $R$-algebra. Suppose $\alpha\in S$ gives a power basis: the family $(\alpha^j)_{0\le j<d}$ is an $R$-basis of $S$. Put $m(X)=\operatorname{minpoly}_R(\alpha)$.

The norm of $\alpha$, defined by the determinant of multiplication by $\alpha$ on $S$, is

$$N_{S/R}(\alpha)=(-1)^d\,m(0)\quad\text{in } R.$$

The sign uses the size of the power basis. Neither a field of coefficients nor a splitting hypothesis is required.

## Sources

- J. S. Milne, [*Fields and Galois Theory*](https://www.jmilne.org/math/CourseNotes/FT.pdf), v5.10 (September 2022), Chapter 5, Proposition 5.44 and the proof of Corollary 5.45, p. 83, for the characteristic polynomial and the signed constant coefficient in a finite field extension, specialized to an element generating that extension. The power-basis formula over a commutative ring is the pinned theorem.
- Mathlib, revision `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`: [Algebra.PowerBasis.norm_gen_eq_coeff_zero_minpoly](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/RingTheory/Norm/Basic.lean#L62 "Algebra.PowerBasis.norm_gen_eq_coeff_zero_minpoly").
