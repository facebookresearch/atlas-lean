# Universal global quantum reachability is undecidable

There is no algorithm that, given a rational-input
[quantum automaton](quantum-automaton-for-reachability.md) and a Boolean
state formula $f$ over its subspaces, decides whether every state on every
infinite path satisfies $f$, including the initial state. This is the
$\mathbf G$ case of [universal reachability](universal-quantum-reachability.md).
The problem remains undecidable with a one-dimensional initial subspace
and a formula $f=\neg V$ for a codimension-one input subspace $V$.

## Depends on

- [Universal reachability for quantum automata](universal-quantum-reachability.md)
- [Decidability by multi-stack machines](../../../computability/decidable-and-recognizable-predicates/tm2-decidable.md)

## Proof depends on

- [Quantum hyperplane emptiness is undecidable](quantum-hyperplane-emptiness-undecidable.md)

## Sources

- Y. Li and M. Ying, “(Un)decidable Problems about Reachability of Quantum
  Systems,” CONCUR 2014, pp. 482–496,
  [doi:10.1007/978-3-662-44584-6_33](https://doi.org/10.1007/978-3-662-44584-6_33);
  [arXiv:1401.6249v1](https://arxiv.org/abs/1401.6249v1), Theorem 2.1
  ($\mathbf G$ case) and the reduction after Theorem 3.3 in §3.3.
