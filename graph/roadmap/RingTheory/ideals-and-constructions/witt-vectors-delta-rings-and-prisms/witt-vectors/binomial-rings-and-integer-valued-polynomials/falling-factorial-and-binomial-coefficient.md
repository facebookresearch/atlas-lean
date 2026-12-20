# The falling factorial as a multiple of the binomial coefficient

Let $R$ be a ring with identity whose multiplication need not be associative or commutative. Its natural powers satisfy $x^0=1$, $x^1=x$ and $x^{i+j}=x^i x^j$ for $x\in R$ and $i,j\in\mathbb N$. Suppose $R$ has a binomial structure: positive integer multiples act injectively on its additive group, and the rising factorial of $x$ of length $n$ is $n!$ times a specified element $B(x,n)$ for every $x\in R$ and $n\in\mathbb N$.

Let $D_n$ be the falling factorial polynomial over $\mathbb Z$. Evaluate each factorial polynomial by adding the powers of the argument with their integer coefficients acting by repeated addition and subtraction. With $\binom{x}{n}=B(x-n\cdot 1+1,n)$, one has

$$
D_n(x)=n!\cdot\binom{x}{n}.
$$

The dot denotes repeated addition. Length zero uses the empty product $1$ and $0!=1$.

## Related results

- [Binomial structure from rising factorials](binomial-structure.md)
- [The binomial coefficient operation on a binomial structure](binomial-coefficient-operation.md)
- [The falling factorial as a polynomial over a ring](../../../../../Algebra/orthogonal-polynomials/rising-and-falling-factorial-polynomials/falling-factorial-polynomial.md)

## Sources

- Mathlib, revision `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`: [Ring.descPochhammer_eq_factorial_smul_choose](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/RingTheory/Binomial.lean#L395 "Ring.descPochhammer_eq_factorial_smul_choose").
