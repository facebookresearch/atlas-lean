# Rivest–Vuillemin: monotone graph properties need quadratically many queries

Rivest and Vuillemin proved the Aanderaa–Rosenberg conjecture: every nontrivial monotone graph property needs a quadratic number of adjacency queries by deterministic decision trees.

**Theorem (Rivest–Vuillemin, 1976).** Every nontrivial monotone property of graphs on $n$ vertices (closed under isomorphism and under adding edges, containing some but not all graphs) has deterministic decision-tree complexity at least $n^2/16$ in the adjacency-bit query model. Moreover, every nontrivial Boolean function on $N$ bits that is invariant under a transitive group and takes different values on the all-zero and all-one inputs is evasive when $N$ is a prime power.

## Expansion

For a function $f$ invariant under a transitive group on a prime-power number $N = p^k$ of variables, the number of inputs of each Hamming weight $0 < w < N$ in $f^{-1}(1)$ is divisible by $p$, so the weight-signed count $\sum_x (-1)^{|x|} f(x)$ differs from $0$ modulo $p$ exactly as $f(0) \ne f(1^N)$; a non-evasive tree forces this sum to vanish. Restricting a monotone graph property to graphs that contain a fixed large clique and are built on a prime-power block then gives the $n^2/16$ bound.

Key unstated prerequisites needed before this node is ready for formalization:

- Decision-tree complexity and evasiveness of Boolean functions.
- Counting argument: a non-evasive function has balanced signed weight $\sum_x (-1)^{|x|} f(x) = 0$.

## Depends on

- [Decision-tree depth and degree of a Boolean function](decision-tree-depth-and-degree-of-a-boolean.md)

## Proof depends on

- [Decision-tree depth and degree of a Boolean function](decision-tree-depth-and-degree-of-a-boolean.md)

## Sources

- R. L. Rivest and J. Vuillemin, "On recognizing graph properties from adjacency matrices", Theoretical Computer Science 3(3) (1976), 371–384, [doi:10.1016/0304-3975(76)90053-0](https://doi.org/10.1016/0304-3975%2876%2990053-0) (main theorem, stated in the abstract and Section 1).
