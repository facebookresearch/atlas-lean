# Base change of monoid algebras

Let $R,S,A,B$ be commutative semirings. Give $S,A,B$ the structure of $R$-algebras and $A$ the structure of an $S$-algebra, with $R\to S\to A$ equal to the given map $R\to A$, and let $M$ be a commutative monoid. Tensoring the monoid algebra $B[M]$ with $A$ over $R$ gives the monoid algebra over $A\otimes_R B$: there is a canonical isomorphism of $S$-algebras $A\otimes_R B[M]\cong(A\otimes_R B)[M]$.

## Idea

An element of a monoid algebra is a finite sum of coefficients times symbols $[m]$, and multiplying two symbols uses the product of their labels. Changing scalars changes the coefficients without changing those labels: a pure tensor $a\otimes p$ goes to the sum whose coefficient at $m$ is $a$ tensored with the coefficient of $p$ at $m$. When the coefficients start in $R$ itself, the companion comparison $A\otimes_R R[M]\cong A[M]$ holds as $A$-algebras. Neither comparison needs $M$ to be finite or a coefficient map to be injective.

## Statements

- [Changing coefficients in a monoid algebra by a tensor product](change-the-coefficient-algebra.md)
- [A pure tensor with a monoid-algebra sum](pure-tensor-with-a-monoid-sum.md)
- [Recovering a monomial with a pure tensor as its coefficient](recover-one-tensor-coefficient.md)
- [Extending scalars from the base semiring of a monoid algebra](extend-scalars-from-the-base.md): take $B=R$ and $S=A$ in the main comparison and identify $A\otimes_R R$ with $A$.
- [Extending the coefficients of a finite monoid-algebra sum](extend-the-coefficients-of-a-sum.md)
- [Recovering a single term after extending scalars](recover-a-basis-symbol.md)

## Sources

- A. Altman and S. Kleiman, [*A Term of Commutative Algebra*](https://web.mit.edu/18.705/www/13Ed.pdf), 1 September 2013, Example (26.12), p. 159, for the basis symbols and their multiplication in the group algebra of a totally ordered abelian group over a field. The example is not a base-change theorem.
