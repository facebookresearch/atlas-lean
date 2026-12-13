# Universal ultimately-forever quantum reachability is undecidable

There is no algorithm that, given a rational-input
[quantum automaton](quantum-automaton-for-reachability.md) and a Boolean
state formula $f$ over its subspaces, decides whether every infinite path
has an index from which onward all its states satisfy $f$. The index may
depend on the path. This is the $\mathbf U$ case of
[universal reachability](universal-quantum-reachability.md).
The problem remains undecidable with a one-dimensional initial subspace
and a formula $f=\neg V$ for a codimension-one input subspace $V$.

## Depends on

- [Universal reachability for quantum automata](universal-quantum-reachability.md)
- [Decidability by multi-stack machines](../../../computability/decidable-and-recognizable-predicates/tm2-decidable.md)

## Proof depends on

- [Universal global quantum reachability is undecidable](quantum-global-reachability-undecidable.md)

## Sources

- Y. Li and M. Ying, “(Un)decidable Problems about Reachability of Quantum
  Systems,” CONCUR 2014, pp. 482–496,
  [doi:10.1007/978-3-662-44584-6_33](https://doi.org/10.1007/978-3-662-44584-6_33);
  [arXiv:1401.6249v1](https://arxiv.org/abs/1401.6249v1), Theorem 2.1
  ($\mathbf U$ case) and §3.3, equation (5) and its proof.
