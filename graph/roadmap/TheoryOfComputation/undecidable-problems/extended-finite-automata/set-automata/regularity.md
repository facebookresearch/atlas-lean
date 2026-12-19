# Regularity of nondeterministic set automaton languages is not semi-decidable

Given a nondeterministic set automaton $A$ over a finite input alphabet $\Sigma$, no algorithm halts and answers yes exactly when $L(A)$ is regular. Regularity means that **there exists** a finite automaton over $\Sigma$ accepting precisely $L(A)$; only $A$, not a candidate finite automaton, is given.

## Depends on

- [Set automata](set-automata.md)
- [Language accepted from a DFA state](../../../regular-languages/automata-and-expressions/kleene-s-theorem/from-state.md)
- [Recognizability by multi-stack machines](../../../computability/decidable-and-recognizable-predicates/tm2-recognizable.md)

## Proof depends on

- [Proof reductions for regularity and deterministic realizability](language-class-reductions.md)

## Sources

- M. Kutrib, A. Malcher and M. Wendlandt, [“Set automata”](https://doi.org/10.1142/S0129054116400062), *International Journal of Foundations of Computer Science* 27(2) (2016), 187–214.
- A. A. Rubtsov and M. N. Vyalyi, “On computational complexity of set automata”, *Information and Computation* 281 (2021), 104797; [arXiv:1704.03730v2, §1.1, Theorem 3](https://arxiv.org/pdf/1704.03730v2#page=3), restating Kutrib, Malcher and Wendlandt.
