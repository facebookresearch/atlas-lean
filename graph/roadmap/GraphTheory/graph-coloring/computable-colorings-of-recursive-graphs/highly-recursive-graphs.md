# Highly recursive graphs

A recursive graph $G=(V,E)$ is *highly recursive* if every vertex has finite degree and a single computable function, on input $v\in V$, returns a code for the entire finite set of neighbors of $v$. An adjacency test answers whether one proposed neighbor belongs to the set; the neighborhood function must return the whole set and halt.

In Gasarch's index for $G$, one program decides membership in $V$. A second total program takes any $x\in\mathbb{N}$ and returns a code for a finite set $F(x)\subseteq\mathbb{N}$. These sets must satisfy $x\in F(y)\iff y\in F(x)$ for all $x,y\in\mathbb{N}$, including labels outside $V$. For distinct $x,y\in V$, the pair $\{x,y\}$ is an edge if and only if $y\in F(x)$.

## Depends on

- [Recursive graphs](recursive-graphs.md)
- [Turing computable equals recursive](../../../TheoryOfComputation/models-of-computation-and-computability/ram-and-alternative-models/equivalence-of-turing-machines-and-recursive-fun/computable-iff-nonempty-tm2-computable.md)

## Proof depends on

## Sources

- W. Gasarch, [A survey of recursive combinatorics](https://www.cs.umd.edu/~gasarch/papers/rcombsur.pdf), *Handbook of Recursive Mathematics*, vol. 2 (1998), §5.1, Definitions 5.5 and 5.8 (neighborhood function and index), p. 31 of the author's copy.
