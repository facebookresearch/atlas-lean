# Tensoring the coefficients of a commutative monoid algebra

Let $R,S,A,B$ be commutative semirings, with a compatible tower $R\to S\to A$ and an $R$-algebra $B$. For a commutative monoid $M$ there is an $S$-algebra isomorphism $A\otimes_R B[M]\to(A\otimes_R B)[M]$. It sends an elementary tensor of $a$ with a term of coefficient $b$ at $m$ to the term of coefficient $a\otimes b$ at $m$.

## Idea

Monoid elements index formal terms. After extension of scalars the indices still multiply in the same monoid; only each coefficient has changed. Each sum has finite support, so this coefficientwise rule also applies when the monoid is infinite. Taking the original coefficients in $R$ gives the comparison $A\otimes_R R[M]\cong A[M]$; it does not require the coefficient map to be injective.

## Statements

- [Base change acts on monoid-algebra coefficients (`MonoidAlgebra.rTensorEquivAlgEquiv`)](base-change-acts-on-monoid-algebra-coefficients.md)
- [A pure tensor with a monoid-algebra sum](pure-tensor-with-a-monoid-sum.md)
- [Recovering a monomial with a pure tensor as its coefficient](recover-one-tensor-coefficient.md)
- [Extending scalars from the base semiring of a monoid algebra](extend-scalars-from-the-base.md): take $B=R$ and $S=A$ in the main comparison and identify $A\otimes_R R$ with $A$.
- [Extending the coefficients of a finite monoid-algebra sum](extend-the-coefficients-of-a-sum.md)
- [Recovering a single term after extending scalars](recover-a-basis-symbol.md)
