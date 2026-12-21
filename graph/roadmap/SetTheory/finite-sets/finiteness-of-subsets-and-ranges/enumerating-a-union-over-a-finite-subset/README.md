# Enumerating a union over a finite subset

Let $S$ be a finitely enumerated subset of a type $A$, and let $T_a$ be a subset of a type $B$ for each $a\in A$. Suppose equality in $B$ is decidable and $T_a$ is finitely enumerated for each $a\in S$. To enumerate the union over $a\in S$ of the sets $T_a$, enumerate $S$ and take the finite union of the corresponding fibre enumerations, counting repeated values only once.

## Idea

Sets assigned outside the original set never enter the computation.

## Statements

- [Enumerating a union over a finite subset (`Set.fintypeBind`)](enumerating-the-union-obtained-by-binding-a-fini.md).
