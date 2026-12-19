# Equivalence of deterministic polynomial register automata on words is undecidable

No algorithm decides, given finite descriptions of two deterministic bottom-up register automata over the same finite ranked alphabet of ranks at most one, whether they define the same partial function. Their registers hold univariate rational polynomials; transition and output terms may use addition, multiplication and composition $P\circ Q=P[x:=Q]$. Determinism means that the input symbol and the child states determine at most one transition. Equality requires the same domain and equal output polynomials on every input in that domain.

**Proof sketch.** Given a two-counter machine, Boiret, Piórkowski and Schmude compare its deterministic polynomial simulator with an automaton that always outputs zero. Both run on the same words: one unary letter per machine transition and a nullary end marker. By Lemma 19 the automata agree on every word exactly when the target state is unreachable. An equivalence test would therefore decide the two-counter reachability problem.

The other assertion of Theorem 20 concerns [functionality over a one-letter alphabet](one-letter-polynomial-functionality.md), not equivalence over that fixed alphabet.

## Depends on

- [Finite descriptions of polynomial register automata](polynomial-register-automaton-descriptions.md)
- [Determinism](deterministic.md)
- [Monadic input](monadic.md)
- [Equivalence of partial functions](equivalence-problem.md)
- [Decidability by multi-stack machines](../../../computability/decidable-and-recognizable-predicates/tm2-decidable.md)

## Proof depends on

- [Undecidability of two-counter control-state reachability](two-counter-control-state-reachability.md)
- [Zeroness of the counter-machine simulator](zeroness-of-the-counter-machine-simulator.md)

## Sources

- A. Boiret, R. Piórkowski and J. Schmude, [“Reducing Transducer Equivalence to Register Automata Problems Solved by ‘Hilbert Method’”](https://doi.org/10.4230/LIPIcs.FSTTCS.2018.48), FSTTCS 2018, §2, Definition 3 and the determinism condition, pp. 48:4–48:5; §4, Lemma 19 and Theorem 20, first assertion, pp. 48:13–48:14.
