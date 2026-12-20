# Problems solvable in polynomial time

Proofs or statements that specific problems lie in P or L: graph reachability (PATH) with its marking machine, undirected connectivity in L, 2-SAT, primality, matching, maximum flow, linear programming, integer programming in fixed dimension, and hypergraph matching and cut questions.

- [2-satisfiability](2-satisfiability/README.md)
- [AKS primality test](aks-primality-test/README.md)
- [Graph reachability](graph-reachability/README.md)
- [Hypergraph k-cut for fixed k](hypergraph-k-cut-for-fixed-k/README.md)
- [Integer programming in fixed dimension](integer-programming-in-fixed-dimension/README.md)
- [Linear programming feasibility](linear-programming-feasibility/README.md)
- [Matching in general graphs](matching-in-general-graphs/README.md)
- [Maximum flow](maximum-flow/README.md)
- [Perfect matchings in dense uniform hypergraphs](perfect-matchings-in-dense-uniform-hypergraphs/README.md)
- [Undirected s-t connectivity](undirected-s-t-connectivity/README.md)

## Strongly polynomial linear programming

- [Exact primal–dual optimization for rational linear programs](exact-primal-dual-lp-optimization.md)
- [Strongly polynomial computation on rational LP data](strongly-polynomial-computation-on-rational-lp-data.md)
- [Is there a strongly polynomial algorithm for general rational linear programming?](general-strongly-polynomial-lp-question.md)

The general question places no sparsity bound on the constraint matrix. Dadush, Koh, Natura, Olver and Végh give a strongly polynomial algorithm for the restricted case of at most two nonzero entries per row or at most two per column ([STOC 2024, abstract and Theorem 1.1](https://doi.org/10.1145/3618260.3649764); [arXiv:2610.26073v1, §1](https://arxiv.org/abs/2610.26073v1)).

- [Rational LP optimization on a strongly polynomial scalar/address RAM](strongly-polynomial-optimization-on-a-scalar-address-ram.md)
