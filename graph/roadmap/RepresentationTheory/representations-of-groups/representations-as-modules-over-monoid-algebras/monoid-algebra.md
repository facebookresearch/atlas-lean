# Monoid algebra and group algebra

Let $R$ be a semiring with identity and let $M$ be a monoid; neither is assumed commutative. The **monoid algebra** $R[M]$ consists of the finite formal sums $\sum_{m\in M}a_m\,m$ with coefficients $a_m\in R$, all but finitely many of them zero. Such a sum is determined by its coefficients. Addition is coefficientwise, and multiplication distributes over addition and satisfies

$$
(a\,m)(b\,n)=(ab)(mn)\qquad(a,b\in R,\ m,n\in M).
$$

The identity is $1_R\,1_M$. When $R$ is a ring and $M$ is a group $G$, finite or infinite, $R[G]$ is the *group ring* of $G$ over $R$. Over a field $F$ it is the *group algebra*, also written $FG$.

## Sources

- Mathlib, [`MonoidAlgebra`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Algebra/MonoidAlgebra/Defs.lean#L71-L82 "MonoidAlgebra"), with its operations: [`MonoidAlgebra.coeff_add`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Algebra/MonoidAlgebra/Defs.lean#L198 "MonoidAlgebra.coeff_add"), [`MonoidAlgebra.one_def`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Algebra/MonoidAlgebra/Defs.lean#L469 "MonoidAlgebra.one_def"), [`MonoidAlgebra.mul_def`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Algebra/MonoidAlgebra/Defs.lean#L500-L502 "MonoidAlgebra.mul_def") and [`MonoidAlgebra.single_mul_single`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Algebra/MonoidAlgebra/Defs.lean#L545-L546 "MonoidAlgebra.single_mul_single").
