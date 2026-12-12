# Ajtai's non-linear time lower bound for Boolean branching programs

Ajtai gave the first exponential size lower bound for Boolean branching programs that run in linear time, for an explicit function counting arithmetic triples in a set.

**Theorem (Ajtai, 2005).** For $X \subseteq \{0, \dots, n-1\}$ let $f_n(X)$ be the parity of the number of pairs $(x,y)$ with $x, y \in X$, $x < y$ and $x + y \in X$. For every integer $k \ge 1$ and every sufficiently small $\varepsilon > 0$, if $n$ is sufficiently large then every Boolean (two-way) branching program that computes $f_n$ in time at most $kn$ on all inputs has size at least $2^{\varepsilon n}$.

## Expansion

A time-$kn$ branching program is decomposed into a bounded number of layers of consecutive steps; by a combinatorial lemma there are two disjoint sets of variables $U, V$ of linear size such that the computation splits into a small number of rectangles over $U \times V$. The function restricted to $U \times V$ is a quadratic form given by a Hankel-like matrix; Ajtai shows that random matrices constant on minor diagonals have every $\delta n \times \delta n$ submatrix of rank at least $c\delta |\log \delta|^{-2} n$, so such forms have small discrepancy on rectangles, contradicting a small program.

Key unstated prerequisites needed before this node is ready for formalization:

- Decomposition of linear-time branching programs into few rectangles (Borodin–Razborov–Smolensky style).
- Rank lower bounds for submatrices of random Hankel matrices over $\mathbb{F}_2$ and the corresponding discrepancy bound.

## Depends on

- [Read-once branching program and space-bounded pseudorandom generator](../../pseudorandomness-and-one-way-functions/space-bounded-and-small-bias-generators/read-once-branching-programs-and-space-bounded-prgs.md)

## Proof depends on

- [Read-once branching program and space-bounded pseudorandom generator](../../pseudorandomness-and-one-way-functions/space-bounded-and-small-bias-generators/read-once-branching-programs-and-space-bounded-prgs.md)

## Sources

- M. Ajtai, "A non-linear time lower bound for Boolean branching programs", Theory of Computing 1 (2005), 149–176, [doi:10.4086/toc.2005.v001a008](https://doi.org/10.4086/toc.2005.v001a008) (main theorem, stated in the abstract and Section 1).
