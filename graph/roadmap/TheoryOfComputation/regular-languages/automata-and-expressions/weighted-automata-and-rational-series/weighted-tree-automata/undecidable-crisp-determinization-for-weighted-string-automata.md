# Crisp-determinizability is undecidable for weighted string automata

There is no algorithm that, given a finite nonempty alphabet $\Gamma$, a computable strong bimonoid
$B$ (its carrier is recursive and its two operations are computable), and a weighted string
automaton $A$ over $\Gamma$ and $B$, decides whether a crisp-deterministic weighted string automaton
over the same alphabet and bimonoid has the same initial algebra semantics as $A$ on every word.

## Depends on

- [Weighted string automata as monadic tree automata](weighted-string-automata-as-monadic-tree-automata.md)
- [Decidability by multi-stack machines](../../../../computability/decidable-and-recognizable-predicates/tm2-decidable.md)

## Proof depends on

- [Crisp-determinizability is undecidable for bottom-up deterministic weighted tree automata](undecidable-crisp-determinization-for-bottom-up-deterministic-tree-automata.md)
- [The one-state weighted tree automaton of a Mealy machine](mealy-machine-as-a-one-state-weighted-tree-automaton.md)
- [Semantics of the monadic encoding of a weighted string automaton](semantics-of-the-monadic-string-automaton.md)

## Sources

- Z. Fülöp, D. Kószó and H. Vogler, [“Crisp-determinization of weighted tree automata over strong bimonoids”](https://doi.org/10.46298/dmtcs.5943), *Discrete Mathematics & Theoretical Computer Science* 23(1) (2021), §8 (computability convention) and §8.5, Corollary 8.11(Ri), p. 40.
