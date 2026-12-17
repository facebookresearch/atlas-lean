# Coordinates as trace polynomials

For any $K$-linear isomorphism $\Phi:L\to K^m$ of a
finite field extension, there are $K$-linearly independent multipliers $a_i\in L$ such that
$\Phi(z)_i=\operatorname{Tr}_{L/K}(a_i z)$. Writing $q=|K|$ and embedding the coordinate in
$L$, it is the value at $z$ of $P_i(X)=\sum_{j=0}^{m-1}(a_i X)^{q^j}$. Its ordinary degree
is exactly $d=q^{m-1}$ and its coefficient at $X^d$ is $a_i^d\ne0$.

## Sources

- V. Guruswami, A. Rudra and M. Sudan, [*Essential Coding Theory*](https://cse.buffalo.edu/faculty/atri/courses/coding-theory/book/web-coding-book.pdf), version of August 26, 2025, §13.3, Proposition 13.3.2, pp. 281–282. The proposition gives independent trace multipliers and exact polynomial degree for a coordinate bijection over a finite field. Here the bijection is supplied and the coefficient at degree $q^{m-1}$ is identified as $a_i^{q^{m-1}}\ne0$.
