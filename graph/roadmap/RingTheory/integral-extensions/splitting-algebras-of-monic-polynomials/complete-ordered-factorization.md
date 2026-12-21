# A complete ordered factorization over an algebra

Let $A$ be a commutative ring with identity, $f\in A[T]$ a monic polynomial of degree $n\ge1$ and $B$ a commutative $A$-algebra with structure map $\phi:A\to B$. Write $f_B$ for the polynomial obtained by applying $\phi$ to each coefficient of $f$.

A **complete ordered factorization** of $f$ over $B$ is a tuple $(b_1,\ldots,b_n)\in B^n$ satisfying

$$
f_B(T)=\prod_{i=1}^n(T-b_i)\quad\text{in }B[T].
$$

Write $F_f(B)$ for the set of these tuples. Equality of tuples is coordinatewise. Entries may repeat and the factors need not be pairwise coprime.

## Depends on

- [Commutative ring with identity](../../../Algebra/rings-and-fields/commutative-ring-with-identity.md)
- [Polynomials in one variable](../../../Algebra/polynomials/univariate-polynomial-arithmetic/polynomial-ring.md)

## Sources

- T. Ekedahl and D. Laksov, [*Splitting algebras, symmetric functions and Galois theory*](https://arxiv.org/pdf/math/0211125v1), *Journal of Algebra and Its Applications* **4** (2005), 59–75, numbering in arXiv:math/0211125v1, §1.1 and §1.3, (1.3.1), p. 3.
