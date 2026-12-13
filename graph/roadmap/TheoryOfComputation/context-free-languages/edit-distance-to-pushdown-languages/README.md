# Edit distance to pushdown languages

The edit distance from one automaton language to another when one side is given by a pushdown automaton, and the decidability and complexity of comparing it with a threshold or with infinity.

- [Edit distance from one language to another](edit-distance-between-languages.md)
- [Nearly deterministic pushdown automata](nearly-deterministic-pushdown-automata.md)
- [Labeling distinguished transitions by their indices](transition-index-automaton.md)
- [Marking an accepting run by one substitution](marking-an-accepting-run.md)
- [The universality step for nearly deterministic pushdown automata](nearly-deterministic-universality-obligation.md)
- [The reduction to threshold edit distance with a deterministic pushdown target](dpda-threshold-reduction-obligation.md)

In [*Edit Distance for Pushdown Automata*](https://lmcs.episciences.org/3927/pdf#page=22), Proposition 4 states that threshold edit distance to a deterministic pushdown automaton is undecidable even when the source is a DFA. The pages above separate the marking construction from the two steps needed for this reduction.

The target matters. Proposition 3 treats a nondeterministic pushdown target: both threshold and finite edit distance are undecidable for each of the four source classes. It also gives undecidability of finite edit distance to a deterministic pushdown target when the source is a pushdown automaton, deterministic or not. In the opposite direction, from pushdown sources to finite targets, Theorem 3.1(1) states EXPTIME-completeness for threshold edit distance. For **finite** edit distance from a DFA to a deterministic pushdown target, the 2017 paper poses coNP-completeness as Conjecture 5.3.
