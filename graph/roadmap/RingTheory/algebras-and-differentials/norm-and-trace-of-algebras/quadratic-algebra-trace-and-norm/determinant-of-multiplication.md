# Multiplication has determinant equal to the quadratic norm

Let $R$ be a commutative ring with identity, let $a,b\in R$, and write $S=R\oplus R\omega$ for the $R$-algebra with $\omega^2=a+b\omega$. For $z=x+y\omega\in S$, let $m_z:S\to S$ denote the $R$-linear map $v\mapsto zv$. Its determinant on the underlying free module is the coordinate norm of $z$:

$$
\det_R(m_z)=N(z)=x^2+bxy-ay^2.
$$

## Sources

- The Stacks Project, revision `58aa52616ac4dd2abbe09658e4f090f126371076`, [exercise on the trace and norm of a finite locally free algebra](https://github.com/stacks/stacks-project/blob/58aa52616ac4dd2abbe09658e4f090f126371076/exercises.tex#L1605-L1611), part (1), for the determinant convention; not the comparison with this coordinate form.
- John Voight, [*Quaternion Algebras*](https://jvoight.github.io/quat-book.pdf), v1.0.7u (5 August 2026), Chapter 3, Exercise 2, p. 43, for the coordinate norm over a field. The pinned identity identifies this norm with the determinant over any commutative base ring.
- Mathlib, revision `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`: [QuadraticAlgebra.det_toLinearMap_eq_norm](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Algebra/QuadraticAlgebra/NormDeterminant.lean#L30 "QuadraticAlgebra.det_toLinearMap_eq_norm").
