# Finitely generated modules and submodules

Let $R$ and $A$ be semirings with $A$ a left $R$-module. Let $M$ be an additive commutative monoid with left module structures over $R$ and $A$ satisfying $(r\cdot a)\cdot x=r\cdot(a\cdot x)$ for every $r\in R$, $a\in A$ and $x\in M$. If $A$ is finitely generated over $R$ and $M$ is finitely generated over $A$, then $M$ is finitely generated over $R$.

## Idea

Pair each generator of $A$ over $R$ with each generator of $M$ over $A$. For a pair $(a,x)$, the element $a\cdot x$ belongs to $M$. These finitely many elements let us use coefficients in $R$ instead of $A$.

## Statements

- [Finite generation in a tower of scalars](finite-generation-in-a-tower-of-scalars.md) (`Module.Finite.trans`).
