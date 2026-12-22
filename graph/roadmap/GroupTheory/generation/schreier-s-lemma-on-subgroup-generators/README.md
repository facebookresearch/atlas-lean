# Schreier's lemma on subgroup generators

Let $H$ be a subgroup of a group $G$, and let $S\subseteq G$ generate $G$ as a group. Choose a set $R$ containing the identity and exactly one element of each right coset of $H$. For $g\in G$, let $\rho(g)$ be the representative in $R$ of the coset $Hg$. Then the elements $rs\rho(rs)^{-1}$, with $r\in R$ and $s\in S$, generate $H$ as a subgroup of $G$. Neither $R$ nor $S$ has to be finite.

## Idea

Think of multiplying a representative $r$ by a generator $s$ as one step between cosets. The element $rs$ need not be the chosen representative of its new coset. Multiplying by the inverse of that representative leaves a correction inside $H$; these corrections are the subgroup generators.

## Statements

- [Generators from a right transversal](generators-from-a-right-transversal.md) — `Subgroup.closure_mul_image_eq` is the main statement.
- [A bound from the subgroup index](a-bound-from-the-subgroup-index.md) — For a finite transversal and a finite generating set, counting the pairs in the construction bounds the number of generators needed.
