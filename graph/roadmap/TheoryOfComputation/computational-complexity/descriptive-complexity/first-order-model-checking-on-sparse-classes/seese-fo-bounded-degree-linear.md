# Seese's linear-time FO model checking on bounded degree

For every fixed degree bound and every fixed first-order sentence, it can be decided in linear time whether a given finite structure of bounded degree satisfies the sentence.

**Theorem (Seese, 1996).** Let $\sigma$ be a finite relational vocabulary and $d \in \mathbb N$. There is a computable function $f$ and an algorithm that, given a first-order $\sigma$-sentence $\varphi$ and a finite $\sigma$-structure $\mathfrak A$ whose Gaifman graph has maximum degree at most $d$, decides whether $\mathfrak A \models \varphi$ in time $f(\varphi, d) \cdot |A|$. In particular, for each fixed $\varphi$ and $d$ the model-checking problem is solvable in linear time.

## Expansion

By Gaifman's theorem $\varphi$ is equivalent to a Boolean combination of basic local sentences of radius at most $r$, bounded in terms of $\varphi$. In a structure of degree at most $d$ every ball of radius $\rho$ has at most $N_\rho = 1 + d + d^2 + \cdots + d^\rho$ elements (one element for $d = 0$), so the $r$-local types of all elements are computed in linear time. To decide whether there are $s$ elements satisfying a given $r$-local formula $\psi$, that is, with an $r$-local type from a given finite set of types, at pairwise distance greater than $2r$: if at least $(s - 1) N_{2r} + 1$ elements satisfy $\psi$, such elements exist, since each chosen element excludes at most $N_{2r}$ elements, itself included; otherwise all elements satisfying $\psi$ form a set of bounded size, and an exhaustive search over its $s$-subsets decides the question. An arbitrary greedy choice is not exact for small numbers of candidates: on a path with five vertices, with $r = 1$ and a formula $\psi$ that is true at every vertex, choosing the middle vertex first blocks every other vertex, although the two endpoints are at distance $4 > 2r$.

Key unstated prerequisites needed before this node is ready for formalization:

- Gaifman's locality theorem
- Ball sizes in graphs of bounded degree
- Threshold-plus-exhaustive-search decision of scattered sets of elements that satisfy a given local formula

## Depends on

None.

## Proof depends on

- [Gaifman's locality theorem](../finite-model-theory/gaifman-locality-theorem.md)

## Sources

- D. Seese, "Linear time computable problems and first-order descriptions", Mathematical Structures in Computer Science 6(6) (1996), 505–526, [doi:10.1017/S0960129500070079](https://doi.org/10.1017/S0960129500070079) (main theorem).
