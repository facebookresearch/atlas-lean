# The norm detects units in a quadratic algebra

Let $R$ be a commutative ring with identity, let $a,b\in R$, and write $S=R\oplus R\omega$ for the $R$-algebra with $\omega^2=a+b\omega$. Write $z=x+y\omega$. Its quadratic norm is $N(z)=x^2+bxy-ay^2$ in $R$. Then

$$
z\in S^\times\quad\Longleftrightarrow\quad N(z)\in R^\times.
$$

The test on the right is invertibility in the base ring, not merely nonvanishing.

## Sources

- John Voight, [*Quaternion Algebras*](https://jvoight.github.io/quat-book.pdf), v1.0.7u (5 August 2026), Chapter 3, Exercise 5, p. 43, states the nonzero-norm criterion over a field for a nonzero algebra with standard involution. In the pinned statement the base is an arbitrary commutative ring and the norm must be a unit.
- Mathlib, revision `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`: [QuadraticAlgebra.isUnit_iff_norm_isUnit](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Algebra/QuadraticAlgebra/Basic.lean#L313 "QuadraticAlgebra.isUnit_iff_norm_isUnit").
