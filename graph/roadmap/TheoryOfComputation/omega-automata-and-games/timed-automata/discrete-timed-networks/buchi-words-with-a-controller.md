# Büchi model checking with a timed controller is undecidable

Given a finite discrete timed controller template $T_C$, a finite worker template $T$, and a nondeterministic Büchi word automaton $A$ over the worker's observable state and clock predicates, no algorithm decides whether every infinite worker execution word is accepted by $A$. The inclusion is required for every $n\geq1$ in the network with one controller and $n$ workers. An infinite worker word records infinitely many steps involving that worker, not merely an infinite global run.

The reduction goes **into** timed networks. Undecidability for asymmetric broadcast is transferred to symmetric broadcast with a controller. Then the broadcast-to-clock simulation, extended to the controller and worker templates, transfers the verification problem to timed networks. The simulated word is read at marked positions; the two systems need not have identical unfiltered words.

## Depends on

- [Parameterized model checking of local executions](local-model-checking.md)
- [Discrete timed networks with rendezvous](timed-network.md)
- [Büchi acceptance condition](../../emptiness-of-b-chi-automata/mem-language-iff.md)
- [Decidability by multi-stack machines](../../../computability/decidable-and-recognizable-predicates/tm2-decidable.md)

## Proof depends on

- [Verification through asymmetric broadcast](broadcast-model-checking-transfer.md)
- [Word projection in the one-clock broadcast encoding](one-clock-broadcast-encoding.md)
- [Specifications on the marked positions of an execution](marker-specifications.md)

## Sources

- B. Aminof, S. Rubin, F. Spegni and F. Zuleger, “Parameterized Model-checking of Discrete-Timed Networks and Symmetric-Broadcast Systems”, *Logical Methods in Computer Science* 21(2), article 27 (2025), [journal version](https://doi.org/10.46298/LMCS-21%282%3A27%292025), [arXiv:2310.02466v4](https://arxiv.org/abs/2310.02466v4), Theorem 3.11(1) (Büchi specifications), Lemma 4.4, the paragraph preceding Theorem 4.6, and Corollary 4.7(1) (Büchi specifications).
