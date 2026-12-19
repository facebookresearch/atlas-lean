# A recursive bipartite graph with no finite recursive coloring

There is a recursive planar graph $G$ with $\chi(G)=2$ and $\chi_r(G)=\infty$. Although two colors suffice without a computability requirement, no computable proper coloring of this graph uses a finite palette.

## Proof sketch

In the construction for Theorem 5.15, take the ordinary chromatic number to be $2$ and the desired recursive chromatic number to be $\infty$. For each candidate program and each finite palette size, the construction reserves a disjoint recursive set of vertex labels. On that set a finite graph defeats the candidate with that palette while retaining a $2$-coloring. The union is recursive and planar; every proposed computable finite coloring fails on its own part.

## Depends on

- [Recursive graphs](recursive-graphs.md)
- [The recursive chromatic number](recursive-chromatic-number.md)

## Proof depends on

## Sources

- W. Gasarch, [A survey of recursive combinatorics](https://www.cs.umd.edu/~gasarch/papers/rcombsur.pdf), *Handbook of Recursive Mathematics*, vol. 2 (1998), §5.2, Lemmas 5.13–5.14, Theorem 5.15 and Corollary 5.16, pp. 33–36 of the author's copy. Note 5.17 distinguishes the corollary from Bean's connected example.
