# Binomial polynomials form an integral basis in one variable

In $\operatorname{Int}(\mathbb Z)\subseteq\mathbb Q[T]$ put $b_0(T)=1$ and, for $n>0$,

$$
b_n(T)=\frac{T(T-1)\cdots(T-n+1)}{n!}.
$$

The polynomials $b_n$ for $n\geq0$ form a basis of the underlying $\mathbb Z$-module: each integer-valued rational polynomial in one variable has exactly one expansion $\sum_n c_n b_n$ with integer coefficients of finite support.

## Depends on

- [Integer-valued rational polynomials in a set of variables](integer-valued-polynomials-on-integer-tuples.md)
- [Polynomials in one variable over a semiring](../../../../../Algebra/polynomials/univariate-polynomial-arithmetic/polynomial-ring.md)
- [Free module](../../../../../LinearAlgebra/bases-and-dimension/free-module.md)
- [The binomial coefficient operation on a binomial structure](binomial-coefficient-operation.md)

## Proof depends on

- [Integer-valued rational polynomials in a set of variables](integer-valued-polynomials-on-integer-tuples.md)
- [Polynomials in one variable over a semiring](../../../../../Algebra/polynomials/univariate-polynomial-arithmetic/polynomial-ring.md)

## Expansion

The missing input is the integral expansion in the falling-factorial polynomials, with uniqueness, recalled by Xantcha, §3, p. 9, and Horel, proof of Proposition 2.1, p. 4.

## Sources

- G. Horel, [*Binomial rings and homotopy theory*](https://geoffroy.horel.org/binomial.pdf), *J. Reine Angew. Math.* **813** (2024), 283–305, DOI `10.1515/crelle-2024-0039`, §2, proof of Proposition 2.2, p. 4 of the author’s copy (the integral direct-sum basis, credited there to Elliott, Lemma 2.2).
