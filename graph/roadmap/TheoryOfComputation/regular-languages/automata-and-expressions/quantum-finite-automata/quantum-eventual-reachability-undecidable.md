# Universal eventual quantum reachability is undecidable

There is no algorithm that, given a rational-input
[quantum automaton](quantum-automaton-for-reachability.md) and a Boolean
state formula $f$ over its subspaces, decides whether every infinite path
visits a state satisfying $f$ at least once (possibly at time zero). This
is the $\mathbf F$ case of [universal reachability](universal-quantum-reachability.md).
The problem remains undecidable with a one-dimensional initial subspace
and a formula of the form $V\wedge\neg W$, for two input subspaces $V$ and $W$.

## Depends on

- [Universal reachability for quantum automata](universal-quantum-reachability.md)
- [Decidability by multi-stack machines](../../../computability/decidable-and-recognizable-predicates/tm2-decidable.md)

## Proof depends on

- [Two-counter machines are universal](../../../equivalence-of-models/counter-machines/two-counter-machines-are-universal.md)

## Sources

- Y. Li and M. Ying, “(Un)decidable Problems about Reachability of Quantum
  Systems,” CONCUR 2014, pp. 482–496,
  [doi:10.1007/978-3-662-44584-6_33](https://doi.org/10.1007/978-3-662-44584-6_33);
  [arXiv:1401.6249v1](https://arxiv.org/abs/1401.6249v1), Theorem 2.1
  ($\mathbf F$ case) and §4, equation (7) and Lemmas 4.1–4.3.
