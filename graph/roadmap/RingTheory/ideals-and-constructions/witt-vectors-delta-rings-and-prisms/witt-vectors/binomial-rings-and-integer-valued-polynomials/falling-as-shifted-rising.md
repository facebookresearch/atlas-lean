# A falling factorial is a shifted rising factorial

Let $R$ be a ring with identity whose multiplication need not be associative or commutative. Its natural powers satisfy $x^0=1$, $x^1=x$ and $x^{i+j}=x^i x^j$ for $x\in R$ and $i,j\in\mathbb N$. For $n\in\mathbb N$, write $D_n$ for the falling factorial polynomial over $\mathbb Z$ and $A_n$ for the rising factorial polynomial over $\mathbb N$. For either polynomial, evaluate at $x$ by summing its coefficients acting by repeated addition on the powers of $x$, using additive inverses for negative coefficients. Then

$$
D_n(x)=A_n(x-n\cdot 1+1).
$$

Here $n\cdot 1$ denotes repeated addition of the unit. Both constant polynomials at $n=0$ are $1$.

## Related results

- [The falling factorial as a polynomial over a ring](../../../../../Algebra/orthogonal-polynomials/rising-and-falling-factorial-polynomials/falling-factorial-polynomial.md)
- [The rising factorial as a polynomial over a semiring](../../../../../Algebra/orthogonal-polynomials/rising-and-falling-factorial-polynomials/rising-factorial-polynomial.md)

## Sources

- Mathlib, revision `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`: [Polynomial.descPochhammer_smeval_eq_ascPochhammer](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/RingTheory/Binomial.lean#L208 "Polynomial.descPochhammer_smeval_eq_ascPochhammer").
