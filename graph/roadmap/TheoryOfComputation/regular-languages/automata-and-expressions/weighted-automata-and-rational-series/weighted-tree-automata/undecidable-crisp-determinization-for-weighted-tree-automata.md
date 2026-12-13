# Crisp-determinizability is undecidable for arbitrary weighted tree automata

There is no algorithm that, given a finite ranked alphabet $\Sigma$ with at least one nullary
symbol, a computable strong bimonoid $B$ (its carrier is recursive and its two operations are
computable), and an arbitrary weighted tree automaton $A$ over $\Sigma$ and $B$, decides whether
there exists a crisp-deterministic weighted tree automaton over the same alphabet and bimonoid whose
initial algebra semantics agrees with that of $A$ on every ground tree.

## Depends on

- [Weighted tree automata over strong bimonoids](weighted-tree-automata-over-strong-bimonoids.md)
- [Decidability by multi-stack machines](../../../../computability/decidable-and-recognizable-predicates/tm2-decidable.md)

## Proof depends on

- [Crisp-determinizability is undecidable for bottom-up deterministic weighted tree automata](undecidable-crisp-determinization-for-bottom-up-deterministic-tree-automata.md)

## Sources

- Z. Fülöp, D. Kószó and H. Vogler, [“Crisp-determinization of weighted tree automata over strong bimonoids”](https://doi.org/10.46298/dmtcs.5943), *Discrete Mathematics & Theoretical Computer Science* 23(1) (2021), §2.2, §8 (computability convention) and Corollary 8.6, p. 39.
