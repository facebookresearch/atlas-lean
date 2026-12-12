# Nerode algebra finiteness is undecidable for bottom-up deterministic weighted tree automata

There is no algorithm that, given a finite ranked alphabet $\Sigma$ with at least one nullary
symbol, a computable strong bimonoid $B$ (its carrier is recursive and its two operations are
computable), and a bottom-up deterministic weighted tree automaton $A$ over $\Sigma$ and $B$,
decides whether the carrier of its Nerode algebra $N(A)$ is finite.

## Depends on

- [Weighted tree automata over strong bimonoids](weighted-tree-automata-over-strong-bimonoids.md)
- [The Nerode algebra of a weighted tree automaton](nerode-algebra-of-a-weighted-tree-automaton.md)
- [Decidability by multi-stack machines](../../../../computability/decidable-and-recognizable-predicates/tm2-decidable.md)

## Proof depends on

- [Effective input for the Mealy-machine reduction](effective-input-for-the-mealy-machine-reduction.md)
- [Finiteness of automaton semigroups is undecidable](../../../../../GroupTheory/semigroups-and-monoids/automaton-semigroups/finiteness-of-automaton-semigroups-undecidable.md)
- [The one-state weighted tree automaton of a Mealy machine](mealy-machine-as-a-one-state-weighted-tree-automaton.md)
- [The carrier of the Nerode algebra is the image of tree evaluation](carrier-of-the-nerode-algebra.md)
- [Image of the one-state Mealy simulation](image-of-the-mealy-simulation.md)

## Sources

- Z. Fülöp, D. Kószó and H. Vogler, [“Crisp-determinization of weighted tree automata over strong bimonoids”](https://doi.org/10.46298/dmtcs.5943), *Discrete Mathematics & Theoretical Computer Science* 23(1) (2021), §2.2, §8 (computability convention) and Theorem 8.7, p. 39.
