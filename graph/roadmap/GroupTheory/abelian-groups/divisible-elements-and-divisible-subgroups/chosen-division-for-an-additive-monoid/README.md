# Chosen division for an additive monoid

Let $A$ be an additive monoid with identity $0_A$. Let $S$ be a set with a distinguished element $0_S$ and a specified scalar operation $(s,x)\mapsto s\cdot x$ from $S\times A$ to $A$. A division structure for this operation chooses a function $d:A\times S\to A$. For every $a\in A$ it satisfies $d(a,0_S)=0_A$ and, whenever $s\ne0_S$, $s\cdot d(a,s)=a$. Neither an inverse operation on $S$ nor uniqueness of the solution is required.

## Idea

For the additive group of rational numbers with natural numbers acting by repeated addition, one can take $d(a,n)=a/n$ for $n>0$. At $n=0$ the prescription is instead $d(a,0)=0$: it does not ask zero times that value to recover $a$.

## Statements

- [Data for solving nonzero scalar equations](data-for-solving-nonzero-scalar-equations.md) — `DivisibleBy`.
