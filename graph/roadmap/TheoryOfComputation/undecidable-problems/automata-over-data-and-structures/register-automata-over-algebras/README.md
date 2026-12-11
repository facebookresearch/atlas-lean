# Register automata over algebras

Register automata whose registers range over an algebra and are updated by its polynomial functions, and the decidability frontier of their functionality and equivalence problems.

- [Register Algebra](register-algebra.md)
- [Is Polynomial](is-polynomial.md)
- [Is Polynomial Tuple](is-polynomial-tuple.md)
- [Register Transition](register-transition.md)
- [Bottom Up Register Automaton](bottom-up-register-automaton.md)
- [Tree](tree.md)
- [Reaches](reaches.md)
- [Semantics](semantics.md)
- [Functional](functional.md)
- [Deterministic](deterministic.md)
- [Equivalence Problem](equivalence-problem.md)
- [Monadic](monadic.md)
- [Composition Language](composition-language.md)
- [Composition Algebra](composition-algebra.md)
- [Bottom up register automata deterministic functional](bottom-up-register-automata-deterministi.md)
- [Bottom-up register automata over an algebra](bottom-up-register-automata-over-an-algebra.md)
- [Finite descriptions of polynomial register automata](polynomial-register-automaton-descriptions.md)
- [Two-counter machines with a total zero-test table](zero-tested-two-counter-table.md)
- [A total zero-test table preserves reachability of a program’s halt label](halt-label-in-the-total-table.md)
- [Control-state reachability for two zero-tested counters is undecidable](two-counter-control-state-reachability.md)
- [The six-register update for a counter-machine transition](six-register-transition-simulation.md)
- [The witness register detects valid counter-machine runs](transition-word-validity-witness.md)
- [The polynomial simulator is identically zero exactly when the target is unreachable](zeroness-of-the-counter-machine-simulator.md)
- [Equivalence of deterministic polynomial register automata on words is undecidable](deterministic-monadic-equivalence.md)
- [Functionality of polynomial register automata on a one-letter alphabet is undecidable](one-letter-polynomial-functionality.md)

With addition and multiplication alone, functionality and equivalence of functional automata over $\mathbb Q[X]$ are decidable. The Hilbert method also gives decidability for algebras simulated by that polynomial ring. With substitution, functionality and equivalence of functional automata are both undecidable even for $\mathbb Q[x]$. The two results above sharpen this in different ways: equivalence already fails to be decidable for deterministic machines on words, and functionality for machines reading words over one letter.

Boiret, Piórkowski and Schmude arrive at composition by reducing macro tree transducer equivalence to equivalence over $\mathbb Q[X]$ with substitution. Undecidability of the latter problem blocks this route to a decision procedure; it does not establish undecidability of macro tree transducer equivalence.

## Sources

- Adrien Boiret, Radosław Piórkowski and Janusz Schmude, [“Reducing Transducer Equivalence to Register Automata Problems Solved by ‘Hilbert Method’”](https://doi.org/10.4230/LIPIcs.FSTTCS.2018.48), FSTTCS 2018, LIPIcs 122, pp. 48:1–48:16; §2, Theorem 4 and Corollary 5, and §4, Theorems 17 and 20. The [authors' version](https://arxiv.org/abs/1806.04361v2) uses the same numbering.
