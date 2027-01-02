# Undecidable acceptance for a fixed reversible two-counter machine

There is a deterministic reversible two-counter machine $M_0$ for which membership in $\operatorname{Acc}(M_0)$ is undecidable. That is, no multi-stack Turing machine decides on every pair $(m,n)\in\mathbb N^2$ whether $M_0$ can reach its final state starting in its initial state with counter values $m,n$. Only the two numbers are input to the proposed decider.

## Depends on

- [Two-counter machines and their normal form](two-counter-machines.md)
- [Decidability by multi-stack machines](../../../../TheoryOfComputation/computability/decidable-and-recognizable-predicates/tm2-decidable.md)

## Proof depends on

- [Some multi-stack machine has an undecidable halting set](../../../../TheoryOfComputation/computability/undecidable-properties-of-programs/halting-problem-and-rice-s-theorem/exists-not-tm2-decidable-tm2-halts-on.md)
- [Decidability transfers along mapping reductions](../../../../TheoryOfComputation/computability/undecidable-properties-of-programs/halting-problem-and-rice-s-theorem/tm2-decidable-of-many-one-reducible.md)

## Expansion

Rodaro and Silva apply the reversible simulation in their Theorem 2 to a universal Turing machine. Separate the simulation from the choice of machine: specify the computable encoding of inputs as counter pairs and prove that reaching the designated final state gives exactly the simulated acceptance predicate. The simulation must preserve the restriction on incoming instructions. Ordinary [two-counter universality](../../../../TheoryOfComputation/equivalence-of-models/counter-machines/two-counter-machines-are-universal.md) does not specify this restriction.

## Sources

- E. Rodaro and P. V. Silva, *Amalgams of inverse semigroups and reversible two-counter machines*, Journal of Pure and Applied Algebra 217 (2013), read as [arXiv:1105.1905v1](https://arxiv.org/abs/1105.1905v1), §3, Theorem 2, p. 7, and the choice of $M_0$ immediately before Corollary 1, p. 9.
