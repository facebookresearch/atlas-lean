# Crisp-determinizability is undecidable for bottom-up deterministic weighted tree automata

There is no algorithm that, given a finite ranked alphabet $\Sigma$ with at least one nullary
symbol, a computable strong bimonoid $B$ (its carrier is recursive and its two operations are
computable), and a bottom-up deterministic weighted tree automaton $A$ over $\Sigma$ and $B$,
decides whether there exists a crisp-deterministic weighted tree automaton over the same alphabet
and bimonoid whose initial algebra semantics agrees with that of $A$ on every ground tree.

## Depends on

- [Weighted tree automata over strong bimonoids](weighted-tree-automata-over-strong-bimonoids.md)
- [Decidability by multi-stack machines](../../../../computability/decidable-and-recognizable-predicates/tm2-decidable.md)

## Proof depends on

- [Effective input for the Mealy-machine reduction](effective-input-for-the-mealy-machine-reduction.md)
- [Finiteness of automaton semigroups is undecidable](../../../../../GroupTheory/semigroups-and-monoids/automaton-semigroups/finiteness-of-automaton-semigroups-undecidable.md)
- [The one-state weighted tree automaton of a Mealy machine](mealy-machine-as-a-one-state-weighted-tree-automaton.md)
- [Crisp recognition by finite image and recognizable fibers](crisp-recognition-by-image-and-fibers.md)
- [Recognizable fibers of the Mealy simulation](recognizable-fibers-of-the-mealy-simulation.md)

## Sources

- Z. Fülöp, D. Kószó and H. Vogler, [“Crisp-determinization of weighted tree automata over strong bimonoids”](https://doi.org/10.46298/dmtcs.5943), *Discrete Mathematics & Theoretical Computer Science* 23(1) (2021), §2.2, §8 (computability convention) and Theorem 8.5, pp. 38–39.
